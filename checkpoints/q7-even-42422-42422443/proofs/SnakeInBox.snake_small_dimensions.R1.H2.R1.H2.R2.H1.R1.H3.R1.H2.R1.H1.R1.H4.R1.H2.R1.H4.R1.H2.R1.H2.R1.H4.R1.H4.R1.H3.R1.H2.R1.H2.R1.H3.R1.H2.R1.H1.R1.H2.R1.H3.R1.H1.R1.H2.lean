import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008898685172187152) (lf 57349) (lf 57349)) (node (lf 127555698237576) (lf 882782499154460684) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510288921) (lf 828739301008506892) (lf 6510288921) (lf 6510288921)) (node (lf 9445872510601273245884) (lf 1098986069003108400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13624500363) (lf 131955220398104) (lf 13624500363) (lf 13624500363)) (node (lf 93694038668630720082395158) (lf 122609640030244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 972870987933220906) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 9002983988851651575868) (lf 3359007) (lf 3359007))) (node (node (lf 85771907383428) (lf 131953878958138) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730652) (lf 1062957277017636932) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846250187) (lf 846767993437601828) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 188431) (lf 131954281218112) (lf 188431) (lf 188431)) (node (lf 15906611397) (lf 7969624018563054534664) (lf 15906611397) (lf 15906611397)) (node (lf 16913440996) (lf 127550328799268) (lf 16913440996) (lf 16913440996)) (lf 1008895937198424092))) (node (node (node (lf 1089541) (lf 8265006115321614434320) (lf 1089541) (lf 1089541)) (node (lf 15839232170) (lf 122606687780902) (lf 15839232170) (lf 15839232170)) (node (lf 1810525) (lf 990868890009862156) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 846774591849726002) (lf 2056383) (lf 2056383))) (node (node (lf 1187981) (lf 131952670900252) (lf 1187981) (lf 1187981)) (node (lf 3825655833) (lf 1004418176765280294) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 990889784489246770) (lf 7852630117) (lf 7852630117)) (node (lf 3522863) (lf 9003074065242245660740) (lf 3522863) (lf 3522863))) (node (node (lf 10330573015638421454856) (lf 119858042699866) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 141300197728441) (lf 1062972121162809418) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980517101) (lf 1044928579017981988) (lf 16980517101) (lf 16980517101)) (lf 3211625)) (node (node (lf 1318945) (lf 8265123247394833252438) (lf 1318945) (lf 1318945)) (node (lf 1071978770998050958) (lf 828737101985251336) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66527500640313) (lf 6936777503711955402790) (lf 66527500640313) (lf 66527500640313)) (lf 11275272259))) (node (node (node (lf 1122439) (lf 1134986279257047056) (lf 1122439) (lf 1122439)) (node (lf 167130062790702) (lf 122609640570962) (lf 167130062790702) (lf 167130062790702)) (node (lf 14832853149) (lf 7969876222341210996748) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 9002983983354093436978) (lf 17248952545) (lf 17248952545))) (node (node (lf 26939175854093) (lf 7896134290838605381660) (lf 26939175854093) (lf 26939175854093)) (node (lf 94902964506261946789871642) (lf 118760074313776) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16577798375) (lf 1044938477575929916) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 9003056064037875679324) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 1080983769014026286) (lf 14698111115) (lf 14698111115)) (node (lf 1695879) (lf 1004421478253002834) (lf 1695879) (lf 1695879)) (node (lf 16040714415) (lf 990889780730806308) (lf 16040714415) (lf 16040714415)) (lf 3187075)) (node (node (lf 15101075617) (lf 1135030259722158176) (lf 15101075617) (lf 15101075617)) (node (lf 133055538446547) (lf 8560090965708674318344) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846250203) (lf 7231952432688632627242) (lf 16846250203) (lf 16846250203)) (lf 131955221094478))) (node (node (node (lf 11342520453) (lf 11275272216) (lf 11342520453) (lf 11342520453)) (node (lf 8929061901273685835922) (lf 122606955348004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287299617) (lf 111060607123492) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293453) (lf 972878680488017976) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 837765199477293102) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 972882535489667132) (lf 4094124061) (lf 4094124061)) (node (lf 15638257833) (lf 127553281785936) (lf 15638257833) (lf 15638257833)) (lf 3457359)) (node (node (lf 103914654638221) (lf 1080969476167958586) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694914) (lf 1099000919121363032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 1062952873400696868) (lf 16577880275) (lf 16577880275)) (lf 131952335257616)) (node (node (lf 96218610196615) (lf 990866691188293640) (lf 96218610196615) (lf 96218610196615)) (node (lf 1531287651155116100) (lf 9002956938666584981512) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 139105067245789) (lf 1098976173398310960) (lf 139105067245789) (lf 139105067245789)) (lf 131951059206160)))) (node (node (node (node (lf 90119) (lf 6715398548333900709904) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 972854491702034444) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15034163414) (lf 945832893064970252) (lf 15034163414) (lf 15034163414)) (node (lf 1007735) (lf 134148203872304) (lf 1007735) (lf 1007735))) (node (node (lf 15944059559941) (lf 117655797940248) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957911) (lf 120959097602084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 107762072191024) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1044942872669454404) (lf 3490079) (lf 3490079))) (node (node (lf 1677910023) (lf 963875884648546368) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 1099000917779185732) (lf 516143) (lf 516143)) (node (lf 1639378441399517284) (lf 972868784883023908) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3318163)) (node (node (lf 1319063) (lf 1080981572138221646) (lf 1319063) (lf 1319063)) (node (lf 129757137682628) (lf 828743704423890952) (lf 129757137682628) (lf 129757137682628)) (node (lf 8121147447) (lf 990907372917112868) (lf 8121147447) (lf 8121147447)) (lf 95668787241006))) (node (node (node (lf 2483134469) (lf 7896134284241535614992) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 14966489136) (lf 26941189349415) (lf 26941189349415)) (node (lf 8389369947) (lf 801717704855011340) (lf 8389369947) (lf 8389369947)) (node (lf 1958079) (lf 882803388868755506) (lf 1958079) (lf 1958079))) (node (node (lf 5301739535) (lf 8264925057125391384604) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 882810541734133802) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 846777894948012088) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 1098997064119550032) (lf 3162419) (lf 3162419))) (node (node (lf 10330573028833030774792) (lf 16107503736) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1153027620231151800) (lf 122609640030288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941733) (lf 103358119936036) (lf 1941733) (lf 1941733)) (lf 3178861)) (node (node (lf 6509830173) (lf 1080987070233313366) (lf 6509830173) (lf 6509830173)) (node (lf 184723389923344) (lf 1044909887320260616) (lf 184723389923344) (lf 184723389923344)) (node (lf 113643749955257345633878072) (lf 9002857875967457067046) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 864793393975787578))) (node (node (node (lf 1237127) (lf 864776894657298456) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 120959098060892) (lf 3959873587) (lf 3959873587)) (node (lf 16980353181) (lf 972854491232206860) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9003056040948131495986) (lf 3162371) (lf 3162371))) (node (node (lf 44531361882121) (lf 8043744272225569259548) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648939) (lf 882803389875388466) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911015) (lf 107762072289348) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 10478020867438799962124) (lf 131953073258542) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1777861) (lf 1044957723190165586) (lf 1777861) (lf 1777861)) (node (lf 1153054011731837160) (lf 909828284765110308) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3416479)) (node (node (lf 352291) (lf 122605479723016) (lf 352291) (lf 352291)) (node (lf 1089990970954113170) (lf 7969822176946659196936) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2072701) (lf 882798990822244394) (lf 2072701) (lf 2072701)) (lf 131956429054048))) (node (node (node (lf 1006739467) (lf 131953072652312) (lf 1006739467) (lf 1006739467)) (node (lf 4094058533) (lf 122607492284452) (lf 4094058533) (lf 4094058533)) (node (lf 106390194929471084095471648) (lf 120956211920932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 9002983986652628320312) (lf 3490065) (lf 3490065))) (node (node (lf 12013707411) (lf 1008901985317683246) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1004413780731969604) (lf 8389140541) (lf 8389140541)) (node (lf 1080992019110461608) (lf 990907376675291218) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211601)) (node (node (lf 121508719730837) (lf 1080987068354265146) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698537163) (lf 1062972122370768988) (lf 14698537163) (lf 14698537163)) (node (lf 16309182643) (lf 945863679390810148) (lf 16309182643) (lf 16309182643)) (lf 102265520603160)) (node (node (lf 8486322024707362447522) (lf 1062972116733624328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564384979) (lf 81373255991308) (lf 14564384979) (lf 14564384979)) (node (lf 141304224719069) (lf 945857082320945200) (lf 141304224719069) (lf 141304224719069)) (lf 6420169578360718196752)))) (node (node (node (node (lf 1204357) (lf 7084369458605781860368) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 1044912086343999500) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357895706) (lf 1098955282677268492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 1062977062656868400) (lf 2105595) (lf 2105595))) (node (node (lf 1206980094170578948) (lf 131956428505112) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 135801968418983) (lf 134153237332004) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 120956211920944) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 8117513256112264724548) (lf 3227941) (lf 3227941))) (node (node (lf 12282159251) (lf 1135012670488936512) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 972888583004946506) (lf 1564847) (lf 1564847)) (node (lf 200119438647396) (lf 1098969576328445988) (lf 200119438647396) (lf 200119438647396)) (lf 3473761)) (node (node (lf 1269911) (lf 1080983771161509966) (lf 1269911) (lf 1269911)) (node (lf 1062970471896088716) (lf 81372987916296) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577781975) (lf 1044953867785797668) (lf 16577781975) (lf 16577781975)) (lf 113260973285454))) (node (node (node (lf 10000343173) (lf 8265123208911926280208) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 107764958527556) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321693) (lf 7231952416195958210572) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 9002893911361545863218) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731956871) (lf 1080963976596471836) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023577) (lf 1004423674591936554) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638241477) (lf 945857086750343224) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 1099008059235991632) (lf 3408183) (lf 3408183))) (node (node (lf 6107389979) (lf 1080963977804431406) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 122610311200848) (lf 565315) (lf 565315)) (node (lf 16175194347) (lf 120952453464100) (lf 16175194347) (lf 16175194347)) (lf 3342701)) (node (node (lf 4362346513) (lf 1135039061855010902) (lf 4362346513) (lf 4362346513)) (node (lf 6107619411) (lf 846751500763267080) (lf 6107619411) (lf 6107619411)) (node (lf 8389615675) (lf 8560262118987189125158) (lf 8389615675) (lf 8389615675)) (lf 1135009371618508858))) (node (node (node (lf 13745036271621) (lf 95668786282520) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816619585683) (lf 127558315311208) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 9003001976861882023948) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 9002857885863061717048) (lf 3178761) (lf 3178761))) (node (node (lf 44533509529617) (lf 9298140883638609985564) (lf 44533509529617) (lf 44533509529617)) (node (lf 9224227824150620029098) (lf 990896933328093234) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908841) (lf 1044942875622441028) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 10478164998020038606860) (lf 864791192066850870) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1777801) (lf 990910678095855704) (lf 1777801) (lf 1777801)) (node (lf 140753663525096) (lf 1062950674377408548) (lf 140753663525096) (lf 140753663525096)) (lf 3408255)) (node (node (lf 1466531) (lf 882780300131205128) (lf 1466531) (lf 1466531)) (node (lf 6241804357) (lf 9002857859474782650376) (lf 6241804357) (lf 6241804357)) (node (lf 68726792364093) (lf 8560262121186212380714) (lf 68726792364093) (lf 68726792364093)) (lf 702640708586242064))) (node (node (node (lf 5033517067) (lf 131953609588760) (lf 5033517067) (lf 5033517067)) (node (lf 7852236857) (lf 107758515421220) (lf 7852236857) (lf 7852236857)) (node (lf 9445746397716005191840) (lf 846767999343362086) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424537) (lf 8560172059089269456956) (lf 3424537) (lf 3424537))) (node (node (lf 12013756563) (lf 864791195288076342) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187741) (lf 1004418178778546244) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 1044953870738718808) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 8117414157133615939724) (lf 8043708263219759530048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314768011) (lf 1062977062656868447) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389599349) (lf 1062957271447273508) (lf 8389599349) (lf 8389599349)) (lf 10939727896)) (node (node (lf 101716168335497) (lf 105012755988492) (lf 101716168335497) (lf 101716168335497)) (node (lf 1777753) (lf 882786900220870668) (lf 1777753) (lf 1777753)) (node (lf 139104664527037) (lf 1098979471933243440) (lf 139104664527037) (lf 139104664527037)) (lf 1080949682139791376)))) (node (node (node (node (lf 1204363) (lf 7084387473004291375120) (lf 1204363) (lf 1204363)) (node (lf 15906349227) (lf 1099000914021089292) (lf 15906349227) (lf 15906349227)) (node (lf 8191345281055680184474) (lf 828739301008605196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 7231952437086679138354) (lf 2105535) (lf 2105535))) (node (node (lf 10537246859) (lf 783718704608559132) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651826838) (lf 860288695038050342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315726437) (lf 882803393432158258) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 8707836088069808390212) (lf 3211559) (lf 3211559))) (node (node (lf 14429905047) (lf 131955758006358) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 990902975072010314) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484331) (lf 882798990016725028) (lf 16980484331) (lf 16980484331)) (lf 3162467)) (node (node (lf 1237135) (lf 1008919574282502222) (lf 1237135) (lf 1237135)) (node (lf 12322920488879407095822) (lf 1062930885047582728) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 66528306077785) (lf 1098999263142838308) (lf 66528306077785) (lf 66528306077785)) (lf 16107503779))) (node (node (node (lf 13221666949) (lf 1008885489422041104) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 122609103700042) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101305051) (lf 7969840193544191967244) (lf 15101305051) (lf 15101305051)) (node (lf 8657838145) (lf 990889780731052082) (lf 8657838145) (lf 8657838145))) (node (node (lf 11745222791) (lf 9297996768450533867548) (lf 11745222791) (lf 11745222791)) (node (lf 12416630952) (lf 107758515421232) (lf 12416630952) (lf 12416630952)) (node (lf 1099008067021611204) (lf 882808890990297148) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359035) (lf 9003056058540317540434) (lf 3359035) (lf 3359035))) (node (node (lf 14698127515) (lf 1080969475362652206) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 134148203995216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 828760191729549348) (lf 16040943823) (lf 16040943823)) (lf 3424633)) (node (node (lf 12953329821) (lf 131956026048602) (lf 12953329821) (lf 12953329821)) (node (lf 133605361377491) (lf 1062924286098276360) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 828755793683021866) (lf 16980599003) (lf 16980599003)) (lf 131954281570368))) (node (node (node (lf 1188963496839159812) (lf 113260972589080) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 837769598262853778) (lf 134153237594228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 97866467393572) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 8560172056890246201400) (lf 3326217) (lf 3326217))) (node (node (lf 720655664502898824) (lf 131951865298972) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548349) (lf 882810542942093372) (lf 1548349) (lf 1548349)) (node (lf 1621361843598311524) (lf 1044946174157324362) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162443)) (node (node (lf 121506572230805) (lf 1080983769550897206) (lf 121506572230805) (lf 121506572230805)) (node (lf 15637979273) (lf 1062968272133914712) (lf 15637979273) (lf 15637979273)) (node (lf 16577896691) (lf 103359462211620) (lf 16577896691) (lf 16577896691)) (lf 734172510832263184)) (node (node (lf 10846928735012479320070) (lf 1004418174752014344) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7852499033) (lf 9002893888271801679880) (lf 7852499033) (lf 7852499033)) (node (lf 114852675792889672121417788) (lf 882803388063301680) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837748699420622864))) (node (node (node (lf 13624254603) (lf 131954280759320) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460931514404) (lf 6375997476) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 876645) (lf 972868788909965350) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 990895278289190972) (lf 3391773) (lf 3391773))) (node (node (lf 85771907383428) (lf 100066833399862) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 1004423676336767044) (lf 12953559197) (lf 12953559197)) (node (lf 15906726091) (lf 1098999265290518620) (lf 15906726091) (lf 15906726091)) (lf 3408215)) (node (node (lf 270359) (lf 1080983770221985856) (lf 270359) (lf 270359)) (node (lf 13624713357) (lf 6567671468958578475016) (lf 13624713357) (lf 13624713357)) (node (lf 138554908754148) (lf 1044946171204288548) (lf 138554908754148) (lf 138554908754148)) (lf 837759151358033948)) (node (node (lf 101166412513416) (lf 860285394758287372) (lf 101166412513416) (lf 101166412513416)) (node (lf 66526963769431) (lf 1044916486806503436) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445872513900345131196) (lf 1098981670956531760) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 819747500822282256))))) (node (node (node (node (node (lf 90117) (lf 131952670801936) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 909804096918732812) (lf 1400875) (lf 1400875)) (node (lf 8120901657) (lf 882782497342259212) (lf 8120901657) (lf 8120901657)) (node (lf 1056891) (lf 115454224498736) (lf 1056891) (lf 1056891))) (node (node (lf 7453250302387237781643) (lf 981902372551442456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 118760074313764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 97866467393584) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 9003002003250161090620) (lf 3408159) (lf 3408159))) (node (node (lf 10470203524) (lf 102265856655418) (lf 10470203524) (lf 10470203524)) (node (lf 532543) (lf 1062957271447494724) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 882796790993436708) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 778263) (lf 1135039060378615872) (lf 778263) (lf 778263)) (node (lf 14832672909) (lf 81372987555848) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 129749620490276) (lf 2023543) (lf 2023543)) (lf 131952335355932))) (node (node (node (lf 872488965) (lf 1080969473349386256) (lf 872488965) (lf 872488965)) (node (lf 15839084684) (lf 105014770171946) (lf 15839084684) (lf 15839084684)) (node (lf 6510321755) (lf 1062926485121531916) (lf 6510321755) (lf 6510321755)) (node (lf 2023663) (lf 7969840214434912895026) (lf 2023663) (lf 2023663))) (node (node (lf 1155205) (lf 92369446699036) (lf 1155205) (lf 1155205)) (node (lf 8120639543) (lf 1004421475300212774) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 1044932980017791026) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 1098993765584617552) (lf 3211569) (lf 3211569))) (node (node (lf 10330573028833030774806) (lf 131956429095008) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 141300197728417) (lf 1098989367538212938) (lf 141300197728417) (lf 141300197728417)) (node (lf 16980517101) (lf 1062942977795899428) (lf 16980517101) (lf 16980517101)) (lf 3228009)) (node (node (lf 2214830105) (lf 1080983771698380886) (lf 2214830105) (lf 2214830105)) (node (lf 53331750412305) (lf 846751500763168776) (lf 53331750412305) (lf 53331750412305)) (node (lf 113643749955258445950812216) (lf 9002812839971183280166) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138549740724348))) (node (node (node (lf 11208351879) (lf 92369445945368) (lf 11208351879) (lf 11208351879)) (node (lf 167129056133136) (lf 118760074805336) (lf 167129056133136) (lf 167129056133136)) (node (lf 16980386013) (lf 8560172032700990390284) (lf 16980386013) (lf 16980386013)) (node (lf 17248952513) (lf 8560280139982768406578) (lf 17248952513) (lf 17248952513))) (node (node (lf 26939175854089) (lf 8043708243428550230044) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550665770) (lf 122610311200816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908967) (lf 1062952876085444668) (lf 1908967) (lf 1908967)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425))) (node (node (lf 14698373275) (lf 1080987067548958766) (lf 14698373275) (lf 14698373275)) (node (lf 1892567) (lf 990907373118521426) (lf 1892567) (lf 1892567)) (node (lf 8855513644349823500462) (lf 1098976173398310948) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847)) (node (node (lf 1008911880453062800) (lf 138554572243064) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119861130453138) (lf 9002812823478508863496) (lf 119861130453138) (lf 119861130453138)) (node (lf 16846250171) (lf 7969840210036866383914) (lf 16846250171) (lf 16846250171)) (lf 131955757965398))) (node (node (node (lf 11342585993) (lf 138549740404760) (lf 11342585993) (lf 11342585993)) (node (lf 4094107699) (lf 12818186276) (lf 4094107699) (lf 4094107699)) (node (lf 106390194929471084095537232) (lf 9932767268) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326221) (lf 1098979471933440056) (lf 3326221) (lf 3326221))) (node (node (lf 5570453523) (lf 864786797241565230) (lf 5570453523) (lf 5570453523)) (node (lf 8389107771) (lf 1004421476776607804) (lf 8389107771) (lf 8389107771)) (node (lf 16175145189) (lf 129752305074256) (lf 16175145189) (lf 16175145189)) (lf 3490127)) (node (node (lf 121508719763613) (lf 9298023806540972556346) (lf 121508719763613) (lf 121508719763613)) (node (lf 12175256455500754599946) (lf 1044956066809110620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 1098981670956531748) (lf 16577880243) (lf 16577880243)) (lf 1134996725959720976)) (node (node (lf 127005338443943) (lf 1004423672310235144) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 8707836055084459556872) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 846777889042399280) (lf 139105067245757) (lf 139105067245757)) (lf 79172890460176)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084333429808762830864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 1004421473555382284) (lf 12550791339) (lf 12550791339)) (node (lf 1794139) (lf 972854491231846412) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 1062964968028782640) (lf 1007711) (lf 1007711))) (node (node (lf 9887580933094851559428) (lf 1135024762163740696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669491) (lf 122610311200804) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 9932767280) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1062957271447371844) (lf 3522847) (lf 3522847))) (node (node (lf 3691192343) (lf 1008911880922333248) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 111057050402890) (lf 1581247) (lf 1581247)) (node (lf 200118431989860) (lf 990883183660941348) (lf 200118431989860) (lf 200118431989860)) (lf 3375457)) (node (node (lf 1319055) (lf 963883578008715342) (lf 1319055) (lf 1319055)) (node (lf 120959836651660) (lf 846758102933405704) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986667575) (lf 1044950569250865188) (lf 7986667575) (lf 7986667575)) (lf 100066833752118))) (node (node (node (lf 4630618117) (lf 8265105194513416765456) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 105015307042866) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241869853) (lf 8117369110137863028748) (lf 6241869853) (lf 6241869853)) (node (lf 9445859000902036996286) (lf 7969876243231931924530) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3154239499) (lf 1080959578549895196) (lf 3154239499) (lf 3154239499)) (node (lf 4362543129) (lf 882798991828877354) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 882806691967041592) (lf 6778560549) (lf 6778560549)) (node (lf 3375413) (lf 1062970465587003472) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 138554572603516) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 118753631862864) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2072813) (lf 107756703318052) (lf 2072813) (lf 2072813)) (lf 3195245)) (node (node (lf 2214797329) (lf 1008923972329013334) (lf 2214797329) (lf 2214797329)) (node (lf 1513262256791076880) (lf 1098953083654012936) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056315) (lf 882796791798988838) (lf 2056315) (lf 2056315)) (lf 1008908582051905594))) (node (node (node (lf 1368199) (lf 927827290380009496) (lf 1368199) (lf 1368199)) (node (lf 3959840787) (lf 120956211945564) (lf 3959840787) (lf 3959840787)) (node (lf 1135030266232520860) (lf 1044912086343876620) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 9003074055346641010738) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398541) (lf 1080981568782778396) (lf 44533509398541) (lf 44533509398541)) (node (lf 103916399648923) (lf 97862910869554) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023655) (lf 945863683820109892) (lf 2023655) (lf 2023655)) (lf 3522881)) (node (node (lf 10478164982626875817996) (lf 1135039059170656302) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908933) (lf 1062964968028889170) (lf 1908933) (lf 1908933)) (node (lf 132507124990184) (lf 101160438923300) (lf 132507124990184) (lf 132507124990184)) (lf 3441021)) (node (node (lf 417827) (lf 122604673695752) (lf 417827) (lf 417827)) (node (lf 6241853523) (lf 846751502105542664) (lf 6241853523) (lf 6241853523)) (node (lf 68727329366109) (lf 8560172049193664806954) (lf 68727329366109) (lf 68727329366109)) (lf 1135030262339436640))) (node (node (node (lf 1812045835) (lf 95665565057048) (lf 1812045835) (lf 1812045835)) (node (lf 7852236851) (lf 105015708942372) (lf 7852236851) (lf 7852236851)) (node (lf 106390194929471083827036192) (lf 127553281785892) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522833) (lf 882808886426894396) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 131953073651758) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 107758515519556) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449976939) (lf 1044950572203835474) (lf 7449976939) (lf 7449976939)) (lf 3244369)) (node (node (lf 121508719730829) (lf 131953878564922) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772278987) (lf 1098999268176199772) (lf 15772278987) (lf 15772278987)) (node (lf 9224480056519836713138) (lf 972885277557686308) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105564055535640)) (node (node (lf 8486285992611741450374) (lf 1099000913752653832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16577667287) (lf 81373256089612) (lf 16577667287) (lf 16577667287)) (node (lf 141304224719037) (lf 972878680487821360) (lf 141304224719037) (lf 141304224719037)) (lf 7084252365015470014480)))) (node (node (node (node (lf 1335429) (lf 8264961079325340647440) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 1062926485121916940) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825607806998102042) (lf 7231871351402665394188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105591) (lf 1099005860212703280) (lf 2105591) (lf 2105591))) (node (node (lf 1206980094371930116) (lf 123153356161048) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010591510958326464662) (lf 134148203995172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 129752305074224) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 9002956971651933814852) (lf 3309861) (lf 3309861))) (node (node (lf 14429642899) (lf 131955221135438) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 972888576562495562) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 93461709930532) (lf 16175177963) (lf 16175177963)) (lf 3490145)) (node (node (lf 1269903) (lf 981897976518230094) (lf 1269903) (lf 1269903)) (node (lf 129757137633420) (lf 945837294735736840) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577781943) (lf 1062968266563715108) (lf 16577781943) (lf 16577781943)) (lf 117659019796566))) (node (node (node (lf 13221568645) (lf 1080983767000760336) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 107762072412228) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057693) (lf 828739302619283468) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 8560199075189475590194) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745239183) (lf 819740902141902876) (lf 11745239183) (lf 11745239183)) (node (lf 106115288719529) (lf 105015306240048) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 972878684514615352) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 8117540285406610391122) (lf 3424567) (lf 3424567))) (node (node (lf 10537361555) (lf 819750797746552878) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 127550328922192) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 127550328537124) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 6509830161) (lf 1080987070501748826) (lf 6509830161) (lf 6509830161)) (node (lf 7718264915) (lf 882780298319101960) (lf 7718264915) (lf 7718264915)) (node (lf 8255135803) (lf 8707836071577133973542) (lf 8255135803) (lf 8255135803)) (lf 963875884313002048))) (node (node (node (lf 9739988966106397196292) (lf 100066832859160) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 129755191083116) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 91269397528612) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 7453367412465659838520) (lf 3211529) (lf 3211529))) (node (node (lf 82209907356971112272592904) (lf 1080987066340999196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9224227824150620029082) (lf 1099000916571226162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621361843598311524) (lf 1062957274131955780) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227973)) (node (node (lf 10478164998020239958028) (lf 8265069186607118663734) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1908873) (lf 990910671653404760) (lf 1908873) (lf 1908873)) (node (lf 7852679251) (lf 1098979471933243428) (lf 7852679251) (lf 7852679251)) (lf 3441023)) (node (node (lf 1315106069256880132) (lf 1004413776705437704) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7852499027) (lf 882780299124572168) (lf 7852499027) (lf 7852499027)) (node (lf 114852675792889672658419804) (lf 9002983978956046925866) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 92368640606224))) (node (node (node (lf 9597722763) (lf 100063611633688) (lf 9597722763) (lf 9597722763)) (node (lf 7852204069) (lf 122608700391460) (lf 7852204069) (lf 7852204069)) (node (lf 1153045214564941984) (lf 882796796362391590) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490073) (lf 9002893916859104002108) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 927841590071377974) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 972885278027612228) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 1062968269248233560) (lf 7181262891) (lf 7181262891)) (lf 3391829)) (node (node (lf 8117414155484147122316) (lf 1080977173152120896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053962173398212746) (lf 1099008059235991647) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 991349) (lf 1098986069003108388) (lf 991349) (lf 991349)) (lf 138549404860440)) (node (node (lf 128105521160359) (lf 76972189581324) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510288983) (lf 81373256351756) (lf 6510288983) (lf 6510288983)) (node (lf 139104664395965) (lf 882808885621522480) (lf 139104664395965) (lf 139104664395965)) (lf 702640714760290320)))) (node (node (node (node (lf 1335435) (lf 8264979093723850162192) (lf 1335435) (lf 1335435)) (node (lf 15906201741) (lf 12819005476) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956933029675162) (lf 846753699786522636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 828760193340211250) (lf 2056439) (lf 2056439))) (node (node (lf 10537246859) (lf 837761900137103388) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 1004410480183771174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 97866467639346) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 9002983993249698086980) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233353) (lf 117659019444310) (lf 48930482233353) (lf 48930482233353)) (node (lf 96718788228421268288176160) (lf 1004423676739420234) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941739) (lf 93463857414180) (lf 1941739) (lf 1941739)) (lf 3195235)) (node (node (lf 1564815) (lf 9298167932724164952142) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339945998) (lf 1098959682066612232) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528306077753) (lf 1062977062656868388) (lf 66528306077753) (lf 66528306077753)) (lf 16107503683))) (node (node (node (lf 882786900221427845) (lf 9298167898639304491024) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1071961176664227982) (lf 9932890192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218715) (lf 9002857861673805905932) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 1062947375842721842) (lf 17249050865) (lf 17249050865))) (node (node (lf 13892968591) (lf 7600923335263932383260) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897448) (lf 122608700391472) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892455) (lf 909830488754569276) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 9003002018643323879512) (lf 3391803) (lf 3391803))) (node (node (lf 12550627475) (lf 9298023799943902789678) (lf 12550627475) (lf 12550627475)) (node (lf 1876165) (lf 134155384815696) (lf 1876165) (lf 1876165)) (node (lf 16040943791) (lf 846774590507466788) (lf 16040943791) (lf 16040943791)) (lf 3449251)) (node (node (lf 15100813469) (lf 1135039062123446362) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 1098953083654111240) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 972870983906361386) (lf 16980598971) (lf 16980598971)) (lf 105564055994432))) (node (node (node (lf 9731907719) (lf 117659019165720) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376620322978) (lf 134150351650911) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 101165002326052) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 8707746009480191049784) (lf 3178765) (lf 3178765))) (node (node (lf 79724123619464) (lf 1135039057962696732) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575931) (lf 882808887433527356) (lf 4362575931) (lf 4362575931)) (node (lf 197920146923622) (lf 1098989369685868618) (lf 197920146923622) (lf 197920146923622)) (lf 3195211)) (node (node (lf 121508719730843) (lf 1080987068085829686) (lf 121508719730843) (lf 121508719730843)) (node (lf 15638143113) (lf 1062968266563772504) (lf 15638143113) (lf 15638143113)) (node (lf 16846332147) (lf 972880879511109668) (lf 16846332147) (lf 16846332147)) (lf 92369916657680)) (node (node (lf 10847144907794593103878) (lf 972882532000006152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852466245) (lf 972852292208951304) (lf 7852466245) (lf 7852466245)) (node (lf 114852565098911132447113276) (lf 97861903990832) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 864770297587499024))) (node (node (node (lf 13624270987) (lf 105561169854488) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 14965932068) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 1098969578476568614) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 1062952873400860732) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 1135007172930797622) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123837) (lf 1044942872669356095) (lf 16980123837) (lf 16980123837)) (node (lf 15906726059) (lf 1062977065341255784) (lf 15906726059) (lf 15906726059)) (lf 3424599)) (node (node (lf 778273) (lf 9298140903429819285568) (lf 778273) (lf 778273)) (node (lf 15906611403) (lf 6789032397843495747592) (lf 15906611403) (lf 15906611403)) (node (lf 16913441010) (lf 115454224498724) (lf 16913441010) (lf 16913441010)) (lf 864780749122306076)) (node (node (lf 127555698237606) (lf 1004400582834143244) (lf 127555698237606) (lf 127555698237606)) (node (lf 53332287348761) (lf 1098959682335047692) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345000124) (lf 107757508788272) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 837761899331797008))))) (node (node (node (node (node (lf 286725) (lf 92368641392656) (lf 286725) (lf 286725)) (node (lf 10994736881380318601250) (lf 76972189941772) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 66526963769369) (lf 909804095509135372) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056887) (lf 118753162035248) (lf 1056887) (lf 1056887))) (node (node (lf 1155085) (lf 1008923970718318616) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 118753631862820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 101165002326064) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 8707908141265799938108) (lf 3440927) (lf 3440927))) (node (node (lf 1237015) (lf 1135009371954053178) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1062972120760156228) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 91264834125860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291)) (node (node (lf 86441664369572614215221262) (lf 8043744299713359953998) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906414733) (lf 765693309640589320) (lf 15906414733) (lf 15906414733)) (node (lf 8121147495) (lf 134148203872292) (lf 8121147495) (lf 8121147495)) (lf 89620667629596))) (node (node (node (lf 2483101701) (lf 864770301345923088) (lf 2483101701) (lf 2483101701)) (node (lf 15839232140) (lf 122606956216362) (lf 15839232140) (lf 15839232140)) (node (lf 68725987057755) (lf 1098955282677366796) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 8117414167024857743410) (lf 2023615) (lf 2023615))) (node (node (lf 1286285) (lf 1134999475544096796) (lf 1286285) (lf 1286285)) (node (lf 35737953558553) (lf 1004423674323501094) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 1062947378527305778) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 1044953867785797712) (lf 3244337) (lf 3244337))) (node (node (lf 10330573028832560988168) (lf 123156577583200) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695649) (lf 1099000918181838922) (lf 141300197695649) (lf 141300197695649)) (node (lf 1974509) (lf 97859890708516) (lf 1974509) (lf 1974509)) (lf 3309929)) (node (node (lf 2214830097) (lf 981902374564741206) (lf 2214830097) (lf 2214830097)) (node (lf 184724396580942) (lf 74772159692808) (lf 184724396580942) (lf 184724396580942)) (node (lf 113643491687329514818043960) (lf 7969822193439333613606) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 131953073610798))) (node (node (node (lf 1171591) (lf 783712100156669976) (lf 1171591) (lf 1171591)) (node (lf 167130062790672) (lf 118757188690008) (lf 167130062790672) (lf 167130062790672)) (node (lf 15101304989) (lf 8707745985290935238668) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 9003001997752602951730) (lf 17248821441) (lf 17248821441))) (node (node (lf 44533509398543) (lf 1080977170736201756) (lf 44533509398543) (lf 44533509398543)) (node (lf 94905178124558541550665754) (lf 129757338239024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 1098981673104474172) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 1008901982096457774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1761415) (lf 1004423677276291154) (lf 1761415) (lf 1761415)) (node (lf 132507192107241) (lf 846777889042399268) (lf 132507192107241) (lf 132507192107241)) (lf 3375485)) (node (node (lf 303139) (lf 860264503768612872) (lf 303139) (lf 303139)) (node (lf 133055269986450) (lf 7231952413996934955016) (lf 133055269986450) (lf 133055269986450)) (node (lf 16846119099) (lf 9002857878166480322602) (lf 16846119099) (lf 16846119099)) (lf 1008926174237950042))) (node (node (node (lf 756683911430455428) (lf 819750793317302296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3825623077) (lf 14965669924) (lf 3825623077) (lf 3825623077)) (node (lf 106389051217826615441096736) (lf 115458653700132) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3408145) (lf 8560262128882793775160) (lf 3408145) (lf 3408145))) (node (node (lf 10134659219) (lf 927837192024866862) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 909834889686761540) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241449) (lf 134150351650896) (lf 15638241449) (lf 15638241449)) (lf 3539279)) (node (node (lf 103914386137229) (lf 1080977172749467706) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 1062970471157170268) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 909834881834975268) (lf 16846315731) (lf 16846315731)) (lf 89620666875928)) (node (node (lf 100616656707719) (lf 1044909887320743944) (lf 100616656707719) (lf 100616656707719)) (node (lf 103367511432038939215151126) (lf 9002983960264349253640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180221) (lf 882806686598234160) (lf 139105067180221) (lf 139105067180221)) (lf 1134986279256260624)))) (node (node (node (node (lf 1106053) (lf 1080959577744588816) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 990868890211549196) (lf 11745452171) (lf 11745452171)) (node (lf 51133398278219) (lf 990868890009763852) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 1044953867785797680) (lf 974943) (lf 974943))) (node (node (lf 1206973497100812292) (lf 131956025802776) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107859607) (lf 127556167467044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 115458653700144) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1098986069003206724) (lf 3178789) (lf 3178789))) (node (node (lf 5838675991) (lf 131954281611328) (lf 5838675991) (lf 5838675991)) (node (lf 1564859) (lf 945866978798223434) (lf 1564859) (lf 1564859)) (node (lf 200119438647402) (lf 1044926379994693668) (lf 200119438647402) (lf 200119438647402)) (lf 3408225)) (node (node (lf 1564833) (lf 9298122896727891165262) (lf 1564833) (lf 1564833)) (node (lf 129755929673868) (lf 882786899952435208) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880279) (lf 1062964968028782628) (lf 16577880279) (lf 16577880279)) (lf 102265857007674))) (node (node (node (lf 4630814725) (lf 1080981567977472016) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 122607493087282) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718605853) (lf 8560090967907697573900) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 8117450195821876772914) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 783712105122873372) (lf 5301985295) (lf 5301985295)) (node (lf 8120705081) (lf 972882534281707562) (lf 8120705081) (lf 8120705081)) (node (lf 15906709733) (lf 909828289731313720) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 1098999263142838352) (lf 3424565) (lf 3424565))) (node (node (lf 3959660571) (lf 138549740404856) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 122610042732624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1957999) (lf 5369102372) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 4362346521) (lf 9298167937122211463254) (lf 4362346521) (lf 4362346521)) (node (lf 184724396580880) (lf 801715503818473480) (lf 184724396580880) (lf 184724396580880)) (node (lf 8389615723) (lf 8560172046994641551398) (lf 8389615723) (lf 8389615723)) (lf 131953878917178))) (node (node (node (lf 1122313) (lf 131951864545304) (lf 1122313) (lf 1122313)) (node (lf 7718002739) (lf 122610311659612) (lf 7718002739) (lf 7718002739)) (node (lf 794719) (lf 1098955282677628940) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 7231970454783723536440) (lf 3227907) (lf 3227907))) (node (node (lf 26940249612297) (lf 8265123215508996046876) (lf 26940249612297) (lf 26940249612297)) (node (lf 138001394393267) (lf 972882534818578482) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577781927) (lf 972885281584382020) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 10478164998020239958042) (lf 1135002771931463726) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613961) (lf 1098993765584724050) (lf 1613961) (lf 1613961)) (node (lf 140753663541484) (lf 945857082320945188) (lf 140753663541484) (lf 140753663541484)) (lf 3539325)) (node (node (lf 1368227) (lf 1004400582565707784) (lf 1368227) (lf 1368227)) (node (lf 5973368901) (lf 7969840191345168711688) (lf 5973368901) (lf 5973368901)) (node (lf 68727329366077) (lf 8707746001783609655338) (lf 68727329366077) (lf 68727329366077)) (lf 16107462776))) (node (node (node (lf 2885787659) (lf 1135002771930857496) (lf 2885787659) (lf 2885787659)) (node (lf 7852154917) (lf 105015977410596) (lf 7852154917) (lf 7852154917)) (node (lf 1153045214564942040) (lf 129752305074212) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375385) (lf 7748515319844572790844) (lf 3375385) (lf 3375385))) (node (node (lf 12013723795) (lf 95668786888750) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 122608700489796) (lf 8389107741) (lf 8389107741)) (node (lf 8255283307) (lf 1098993767732379730) (lf 8255283307) (lf 8255283307)) (lf 3293521)) (node (node (lf 6936696433977169445004) (lf 1135039059975962682) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893197963) (lf 1098999263142862940) (lf 13893197963) (lf 13893197963)) (node (lf 2007157) (lf 990899676335603748) (lf 2007157) (lf 2007157)) (lf 123156241842200)) (node (node (lf 8486322021408760414342) (lf 105013293711372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564384919) (lf 828743704692326412) (lf 14564384919) (lf 14564384919)) (node (lf 141304224653501) (lf 990893079265738800) (lf 141304224653501) (lf 141304224653501)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1204359) (lf 1080963975791165456) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1098983321835044876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 7231889365801174908940) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 1099008059235991600) (lf 2105583) (lf 2105583))) (node (node (lf 86321394720907) (lf 16107110424) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 134155384815652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089999768121016482) (lf 134150351650864) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326245) (lf 8117540277710028996676) (lf 3326245) (lf 3326245))) (node (node (lf 12282159239) (lf 113260972933198) (lf 12282159239) (lf 12282159239)) (node (lf 70922862534705) (lf 1004421477716131914) (lf 70922862534705) (lf 70922862534705)) (node (lf 16175177963) (lf 828755793682972708) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 1564827) (lf 9298140911126400680014) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 972858892500008968) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1098997064119549988) (lf 16577650871) (lf 16577650871)) (lf 123156577935456))) (node (node (node (lf 10000375941) (lf 9298140877041540218896) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 122608701046852) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369885) (lf 7969822179145682452492) (lf 8389369885) (lf 8389369885)) (node (lf 8658034785) (lf 9002920932959310135346) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892722831) (lf 7084387479601361141788) (lf 13892722831) (lf 13892722831)) (node (lf 105565532897448) (lf 105015708942384) (lf 105565532897448) (lf 105565532897448)) (node (lf 15906676933) (lf 1044936278552674360) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 9002984000946279481426) (lf 3506487) (lf 3506487))) (node (node (lf 10537361547) (lf 9297978763947629002798) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 129749620613200) (lf 680003) (lf 680003)) (node (lf 16175194319) (lf 129749620228132) (lf 16175194319) (lf 16175194319)) (lf 3252619)) (node (node (lf 6510092321) (lf 1008926171352268890) (lf 6510092321) (lf 6510092321)) (node (lf 63228026183699) (lf 972852292208689160) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599027) (lf 9002983976757023670310) (lf 16980599027) (lf 16980599027)) (lf 981890282822516800))) (node (node (node (lf 1188959098322862084) (lf 102265856147480) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133602945163411) (lf 129752305074271) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843423) (lf 93468420816932) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 882806687403638840) (lf 3227913) (lf 3227913))) (node (node (lf 82209907429036952849072140) (lf 1008892086491807772) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9224227824150619963546) (lf 882810542673657912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621361843598311524) (lf 1098986071150985284) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3293509)) (node (node (lf 86322065875085) (lf 1080977172481032246) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638143173) (lf 1004423677678944344) (lf 15638143173) (lf 15638143173)) (node (lf 7852679219) (lf 882808885621522468) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 1368103) (lf 74773166686216) (lf 1368103) (lf 1368103)) (node (lf 7852417093) (lf 7748515291257270468616) (lf 7852417093) (lf 7852417093)) (node (lf 114852675792889672658419772) (lf 828760191729549360) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 783705503086870544))) (node (node (node (lf 10403029131) (lf 131953878056984) (lf 10403029131) (lf 10403029131)) (node (lf 7852236837) (lf 111057050353700) (lf 7852236837) (lf 7852236837)) (node (lf 1153045214564909216) (lf 91269397872678) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522841) (lf 8560199080687033729084) (lf 3522841) (lf 3522841))) (node (node (lf 14161436819) (lf 1008906383364194358) (lf 14161436819) (lf 14161436819)) (node (lf 12685107357) (lf 1004421477313478724) (lf 12685107357) (lf 12685107357)) (node (lf 16040960235) (lf 1098997066267263064) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 8117414157133615890572) (lf 8043744292016778559552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832722117) (lf 1099008066416705644) (lf 14832722117) (lf 14832722117)) (node (lf 1024117) (lf 111056043720740) (lf 1024117) (lf 1024117)) (lf 92369916755996)) (node (node (lf 128104447402121) (lf 122604942032908) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120901719) (lf 972858892768444428) (lf 8120901719) (lf 8120901719)) (node (lf 139104127525053) (lf 103359462211632) (lf 139104127525053) (lf 139104127525053)) (lf 9297861653864642740240)))) (node (node (node (node (lf 1335443) (lf 1080966174814453776) (lf 1335443) (lf 1335443)) (node (lf 15906349197) (lf 14966489124) (lf 15906349197) (lf 15906349197)) (node (lf 9224371956933029609626) (lf 882782497342357516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 9002839868166017318962) (lf 2056431) (lf 2056431))) (node (node (lf 1155211) (lf 864783497901375516) (lf 1155211) (lf 1155211)) (node (lf 1515577) (lf 1004413778718703654) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 945853788215459890) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 9003002007648207601732) (lf 3195179) (lf 3195179))) (node (node (lf 48932092846089) (lf 1135024765116842070) (lf 48932092846089) (lf 48932092846089)) (node (lf 96718788228421268019740704) (lf 1044946171204460618) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175177957) (lf 972870983906312228) (lf 16175177957) (lf 16175177957)) (lf 3228003)) (node (node (lf 1826959) (lf 131955220742222) (lf 1826959) (lf 1826959)) (node (lf 16040714443) (lf 74770012209160) (lf 16040714443) (lf 16040714443)) (node (lf 66528305946681) (lf 1099005860212703268) (lf 66528305946681) (lf 66528305946681)) (lf 11275272227))) (node (node (node (lf 2617319431) (lf 131951059992592) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 14966489168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977949) (lf 7453367388276404027404) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 1098976173398556722) (lf 17249050849) (lf 17249050849))) (node (node (lf 7600842263877932630150) (lf 1080969474154692636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12886417576) (lf 111057050353712) (lf 12886417576) (lf 12886417576)) (node (lf 7047274535) (lf 103364025778236) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 8707908156658962727000) (lf 3440955) (lf 3440955))) (node (node (lf 14698111123) (lf 1080977171944161326) (lf 14698111123) (lf 14698111123)) (node (lf 1613957) (lf 972892981051457618) (lf 1613957) (lf 1613957)) (node (lf 16040911055) (lf 97861903990820) (lf 16040911055) (lf 16040911055)) (lf 3506553)) (node (node (lf 12953329809) (lf 131956428701792) (lf 12953329809) (lf 12953329809)) (node (lf 133605092909203) (lf 7231925392399170682888) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315739) (lf 6936777505910978658346) (lf 16846315739) (lf 16846315739)) (lf 1135012670153392192))) (node (node (node (lf 11342520455) (lf 123156577386520) (lf 11342520455) (lf 11342520455)) (node (lf 1089971177395601554) (lf 134155385077876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 103364025614372) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 9002893914660080746552) (lf 3195149) (lf 3195149))) (node (node (lf 87970662170764) (lf 1134992876326813724) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738222026781) (lf 909830485197799484) (lf 35738222026781) (lf 35738222026781)) (node (lf 197920146923620) (lf 118757188632656) (lf 197920146923620) (lf 197920146923620)) (lf 3342667)) (node (node (lf 103914654638229) (lf 131953610129462) (lf 103914654638229) (lf 103914654638229)) (node (lf 127557845942408) (lf 1098997069152944216) (lf 127557845942408) (lf 127557845942408)) (node (lf 16443662547) (lf 990895278289027108) (lf 16443662547) (lf 16443662547)) (lf 864780748316999696)) (node (node (lf 10847144912192639614982) (lf 972852292678778888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7852499013) (lf 1098953083654373384) (lf 7852499013) (lf 7852499013)) (node (lf 114852675792886373586534460) (lf 1044932977064558640) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 963849490866044944))) (node (node (node (lf 11476885643) (lf 963883575726948376) (lf 11476885643) (lf 11476885643)) (node (lf 31339772698647) (lf 115461539381284) (lf 31339772698647) (lf 31339772698647)) (node (lf 942187) (lf 846770198366617642) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 1098981670956695612) (lf 3490077) (lf 3490077))) (node (node (lf 10470203538) (lf 864793394311331898) (lf 10470203538) (lf 10470203538)) (node (lf 139101174472861) (lf 1044942878508122180) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943819) (lf 1099005862360285288) (lf 16040943819) (lf 16040943819)) (lf 3539287)) (node (node (lf 221207) (lf 1080987068756918336) (lf 221207) (lf 221207)) (node (lf 14832722061) (lf 6936606350433440595976) (lf 14832722061) (lf 14832722061)) (node (lf 16443654372) (lf 118753162035236) (lf 16443654372) (lf 16443654372)) (lf 963859940924637212)) (node (node (lf 127554691580040) (lf 860288693293219852) (lf 127554691580040) (lf 127554691580040)) (node (lf 66526426882073) (lf 747674506507878412) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513899808129212) (lf 972885277557686320) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 864783497096069136))))) (node (node (node (node (node (lf 548869) (lf 1134999474738790416) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 972882532268441612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101272279) (lf 76971182948364) (lf 15101272279) (lf 15101272279)) (node (lf 1056863) (lf 120952453726256) (lf 1056863) (lf 1056863))) (node (node (lf 15944059559947) (lf 131955757334552) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957927) (lf 122610042732580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 103364025614384) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 972885277557784644) (lf 3473695) (lf 3473695))) (node (node (lf 1677910035) (lf 927847087629516864) (lf 1677910035) (lf 1677910035)) (node (lf 516151) (lf 1098986069003329604) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 945847186716147748) (lf 1941613) (lf 1941613)) (lf 3342685)) (node (node (lf 1319067) (lf 8265105228598277226574) (lf 1319067) (lf 1319067)) (node (lf 15906611341) (lf 801722106659618824) (lf 15906611341) (lf 15906611341)) (node (lf 8121147479) (lf 972892974139195428) (lf 8121147479) (lf 8121147479)) (lf 1134996726765027356))) (node (node (node (lf 4630585349) (lf 9298023783451228373008) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 12819005488) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 7231925394598193938444) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 9002857882564526833714) (lf 1958111) (lf 1958111))) (node (node (lf 3154255887) (lf 6715398554930970476572) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 1099000915765919782) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 1098976175546335282) (lf 7852564549) (lf 7852564549)) (node (lf 3326257) (lf 1062968266563715152) (lf 3326257) (lf 3326257))) (node (node (lf 84628054252200188107210760) (lf 1135030262674980960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 869299194305118368) (lf 115455096930384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980484325) (lf 101158828245028) (lf 16980484325) (lf 16980484325)) (lf 3342697)) (node (node (lf 4362346525) (lf 9298140915524447191126) (lf 4362346525) (lf 4362346525)) (node (lf 1513262256791076880) (lf 972852292208590856) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 113643749955258445145505848) (lf 7969840207837843128358) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 131953610481718))) (node (node (node (lf 11208417415) (lf 819740897712504856) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 122610043224152) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 9002893890470824935436) (lf 139103322218653) (lf 139103322218653)) (node (lf 1157563658807279808) (lf 8707908135768241799218) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 26939175837705) (lf 927827293198991388) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558541550600218) (lf 882810542271004722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1958119) (lf 909834886801080388) (lf 1958119) (lf 1958119)) (lf 3440961)) (node (node (lf 1286173) (lf 9298167915131978907694) (lf 1286173) (lf 1286173)) (node (lf 126458200178822) (lf 1044950569250971730) (lf 126458200178822) (lf 126458200178822)) (node (lf 1153054011731837160) (lf 882806686598234148) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3391869)) (node (node (lf 319523) (lf 1004379691844468744) (lf 319523) (lf 319523)) (node (lf 133055538421906) (lf 828737103596027912) (lf 133055538421906) (lf 133055538421906)) (node (lf 9298289549712696230074) (lf 7453367404769078444074) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131956026400858))) (node (node (node (lf 1138699) (lf 1008901980485435416) (lf 1138699) (lf 1138699)) (node (lf 7852204083) (lf 105015306240036) (lf 7852204083) (lf 7852204083)) (node (lf 106390194929471084095537184) (lf 118757188632612) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457297) (lf 8707836081472738623544) (lf 3457297) (lf 3457297))) (node (node (lf 10403094675) (lf 963865989043896366) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 909834883244310596) (lf 4362575901) (lf 4362575901)) (node (lf 16175145129) (lf 972892978165776466) (lf 16175145129) (lf 16175145129)) (lf 3178833)) (node (node (lf 121506572181645) (lf 1080981570796044346) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519691862294538) (lf 1062970465587028060) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 107757508788260) (lf 16846315699) (lf 16846315699)) (lf 11275624472)) (node (node (lf 127005875314855) (lf 1062924286098661384) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856315822102) (lf 9003056017858387312648) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141304224719085) (lf 101160438923312) (lf 141304224719085) (lf 141304224719085)) (lf 756690508969115664)))) (node (node (node (node (lf 1138821) (lf 783705508053106704) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1004423672578670604) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357961242) (lf 1062926485121433612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 1062968266563715120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094371930122) (lf 1135026961187029016) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669479) (lf 129757338239012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 118757188632624) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7969939303522319876164) (lf 3195173) (lf 3195173))) (node (node (lf 5838921751) (lf 105564391538752) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 1004418179181199434) (lf 1564855) (lf 1564855)) (node (lf 1639378441399517284) (lf 1062940778772611108) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440993)) (node (node (lf 1826977) (lf 8265123242996786741326) (lf 1826977) (lf 1826977)) (node (lf 129757137682572) (lf 909808497716707336) (lf 129757137682572) (lf 129757137682572)) (node (lf 16577880247) (lf 990910671452045348) (lf 16577880247) (lf 16577880247)) (lf 105564391891008))) (node (node (node (lf 9463472261) (lf 963849493148254224) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 105015978131516) (lf 96218744414351) (lf 96218744414351)) (node (lf 8389402717) (lf 9002812825677532119052) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 8707746006181656166450) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956875) (lf 9297942725255005323292) (lf 9731956875) (lf 9731956875)) (node (lf 8120639513) (lf 990896932791222314) (lf 8120639513) (lf 8120639513)) (node (lf 16443580645) (lf 101165002522680) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1099005860212703312) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 8264961095818015064110) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 120952655151184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 118753161773092) (lf 7449731119) (lf 7449731119)) (lf 3309933)) (node (node (lf 6509830169) (lf 131955757613142) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 828737101985349640) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 8707745999584586399782) (lf 8389615707) (lf 8389615707)) (lf 102265521111098))) (node (node (node (lf 13745036271623) (lf 85769960259608) (lf 13745036271623) (lf 13745036271623)) (node (lf 92487031319406406267060242) (lf 127553281785951) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778331) (lf 8560262104693537964044) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 7969840217733447778360) (lf 3326211) (lf 3326211))) (node (node (lf 44533509398537) (lf 1080983767806066716) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010609527555859234970) (lf 1004421476105519154) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892519) (lf 990899680093896772) (lf 1892519) (lf 1892519)) (lf 3178821)) (node (node (lf 85837127663781805736280076) (lf 1080969475899523126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908953) (lf 1099000918718709842) (lf 1908953) (lf 1908953)) (node (lf 140753663541480) (lf 972878680487821348) (lf 140753663541480) (lf 140753663541480)) (lf 3383707)) (node (node (lf 1400995) (lf 882810539452432392) (lf 1400995) (lf 1400995)) (node (lf 7852466259) (lf 8560136001704948105224) (lf 7852466259) (lf 7852466259)) (node (lf 68727329235005) (lf 909820588586516522) (lf 68727329235005) (lf 68727329235005)) (lf 138554572562556))) (node (node (node (lf 5033271307) (lf 864791188308672536) (lf 5033271307) (lf 5033271307)) (node (lf 4094107685) (lf 107764957872164) (lf 4094107685) (lf 4094107685)) (node (lf 1013431976714764448) (lf 134150351650852) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408153) (lf 7969876248729490063420) (lf 3408153) (lf 3408153))) (node (node (lf 14161207443) (lf 1135002774884286510) (lf 14161207443) (lf 14161207443)) (node (lf 12953559227) (lf 945863680263340100) (lf 12953559227) (lf 12953559227)) (node (lf 7315742795) (lf 990910675210174552) (lf 7315742795) (lf 7315742795)) (lf 3342673)) (node (node (lf 8117288054694580748428) (lf 7896134310629814681664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772377291) (lf 1099000919389798492) (lf 15772377291) (lf 15772377291)) (node (lf 8389599349) (lf 1044942872669356068) (lf 8389599349) (lf 8389599349)) (lf 16107462680)) (node (node (lf 8486322024707295297670) (lf 122605479755788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061571222) (lf 846758103201841164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527069) (lf 1062950674377408560) (lf 139104664527069) (lf 139104664527069)) (lf 8264843985735028801552)))) (node (node (node (node (lf 1335431) (lf 819734305072136208) (lf 1335431) (lf 1335431)) (node (lf 12684976269) (lf 1098955282677751820) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956933029675210) (lf 801717702841729036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 6936804531906789441586) (lf 2105567) (lf 2105567))) (node (node (lf 9731940491) (lf 138554572242968) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925142) (lf 860285396503117862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 846774596413128754) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8560262135479863541828) (lf 3162407) (lf 3162407))) (node (node (lf 14429642887) (lf 1008923975550238806) (lf 14429642887) (lf 14429642887)) (node (lf 96716463925156082222497824) (lf 990902981514461258) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16980484331) (lf 846770192460890148) (lf 16980484331) (lf 16980484331)) (lf 3539297)) (node (node (lf 1826971) (lf 1080987069696442446) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 1044916486538067976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440295513) (lf 1044956066809085988) (lf 66528440295513) (lf 66528440295513)) (lf 16107503651))) (node (node (node (lf 13221601413) (lf 1080987065535692816) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 111060607295562) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492374438441861148) (lf 846753701128798220) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034753) (lf 945853783786258482) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222795) (lf 1080966175619760156) (lf 11745222795) (lf 11745222795)) (node (lf 12886417590) (lf 107764957872176) (lf 12886417590) (lf 12886417590)) (node (lf 16443547845) (lf 1098979474081218616) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 9003002015344788996178) (lf 3522871) (lf 3522871))) (node (node (lf 12550643867) (lf 1080966176827719726) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 129757338239056) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 134148203610148) (lf 16175194287) (lf 16175194287)) (lf 3375481)) (node (node (lf 10805813393) (lf 9298167939321234718810) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222074355730) (lf 990866690986606600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599019) (lf 801734195516145706) (lf 16980599019) (lf 16980599019)) (lf 1008911880586788928))) (node (node (node (lf 1188963496839159814) (lf 105564391079960) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 133603213598867) (lf 129757338566764) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 9932505124) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 7969876246530466807864) (lf 3293449) (lf 3293449))) (node (node (lf 88520417976457) (lf 9298167905236374257692) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 945860937456959544) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 197919140266084) (lf 111060607172682) (lf 197919140266084) (lf 197919140266084)) (lf 3342661)) (node (node (lf 103914386186389) (lf 1080981570527608886) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564237449) (lf 1044957723592818776) (lf 14564237449) (lf 14564237449)) (node (lf 7718199347) (lf 909830483788398628) (lf 7718199347) (lf 7718199347)) (lf 3539327)) (node (node (lf 56628003266567) (lf 122604673957896) (lf 56628003266567) (lf 56628003266567)) (node (lf 6241853509) (lf 7969876220142187741192) (lf 6241853509) (lf 6241853509)) (node (lf 114852675792889672658288700) (lf 846774590507466800) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819734300642705424))) (node (node (node (lf 11476770955) (lf 1008911876090232856) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460931514418) (lf 122609103093796) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 843877) (lf 945847191145693222) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 972880879511273532) (lf 3375389) (lf 3375389))) (node (node (lf 7748434236364146507923) (lf 131953610522678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 990899676537126980) (lf 16980091067) (lf 16980091067)) (node (lf 16846266603) (lf 1062970468271489116) (lf 16846266603) (lf 16846266603)) (lf 3359063)) (node (node (lf 270363) (lf 1080981571198697536) (lf 270363) (lf 270363)) (node (lf 15906463941) (lf 666609719791681544) (lf 15906463941) (lf 15906463941)) (node (lf 138554908754148) (lf 972888576092618788) (lf 138554908754148) (lf 138554908754148)) (lf 819744752848519196)) (node (node (lf 128105521160329) (lf 1004393985764278284) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973401625) (lf 990873291277959180) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131228) (lf 972880879511109680) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 783718703803252752)))) (node (node (node (node (lf 729663413244969092) (lf 837748703581650960) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12617859212) (lf 105014501736486) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956382669815962) (lf 972854491231944716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 7231970451485188653106) (lf 2056415) (lf 2056415))) (node (node (lf 10537279629) (lf 1008898685977493532) (lf 10537279629) (lf 10537279629)) (node (lf 4362543159) (lf 122606687223846) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 972875385979732018) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 8707908145663846449220) (lf 3359023) (lf 3359023))) (node (node (lf 10330428900450345598984) (lf 131956026441818) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115557171361) (lf 1062960569982378058) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177957) (lf 990885382684229668) (lf 16175177957) (lf 16175177957)) (lf 3178857)) (node (node (lf 8191210140627507527822) (lf 1135039061318139982) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197967) (lf 801715503818375176) (lf 13893197967) (lf 13893197967)) (node (lf 70926621024345) (lf 1099008059235991588) (lf 70926621024345) (lf 70926621024345)) (lf 11275624568))) (node (node (node (lf 11208302727) (lf 1135039057157390352) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622097) (lf 115461539922002) (lf 35737416622097) (lf 35737416622097)) (node (lf 16980353243) (lf 882782498147827724) (lf 16980353243) (lf 16980353243)) (node (lf 17249050817) (lf 8560262125584258891826) (lf 17249050817) (lf 17249050817))) (node (node (lf 1187857) (lf 9298023790048298139676) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 122609103093808) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 972880883537870908) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 9003056061838852423768) (lf 3506491) (lf 3506491))) (node (node (lf 12550627467) (lf 1080981569990737966) (lf 12550627467) (lf 12550627467)) (node (lf 1761487) (lf 972892974609006674) (lf 1761487) (lf 1761487)) (node (lf 16040911023) (lf 972875381952888868) (lf 16040911023) (lf 16040911023)) (lf 3539321)) (node (node (lf 15100813457) (lf 1135039062526099552) (lf 15100813457) (lf 15100813457)) (node (lf 133605361344659) (lf 801715505831755784) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315707) (lf 7231925411090868355114) (lf 16846315707) (lf 16846315707)) (lf 1008919577168183374))) (node (node (node (lf 9731907717) (lf 16107503640) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376418857106) (lf 105014500835364) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555800657) (lf 107762072191012) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 7969903268128231079992) (lf 3244301) (lf 3244301))) (node (node (lf 87970662154376) (lf 819750800967778350) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723839311931) (lf 1004418178241675324) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 120956211920976) (lf 16175145191) (lf 16175145191)) (lf 3359055)) (node (node (lf 121506840682645) (lf 1135039059707527222) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 1098997064119607384) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 1044938474622779428) (lf 16443662515) (lf 16443662515)) (lf 1008895936393117712)) (node (node (lf 100617059377319) (lf 1004421473286946824) (lf 100617059377319) (lf 100617059377319)) (node (lf 1531287651155116114) (lf 7969939270536971042824) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 139105067245805) (lf 1062947375842476080) (lf 139105067245805) (lf 139105067245805)) (lf 1008885487810838544))) (node (node (node (lf 13624369291) (lf 1008919572671741976) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508519) (lf 115455096930340) (lf 65424767508519) (lf 65424767508519)) (node (lf 106994141370981130044981282) (lf 882798995385647146) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 8560262131081817030716) (lf 3522845) (lf 3522845))) (node (node (lf 10000416900) (lf 1008908582387449914) (lf 10000416900) (lf 10000416900)) (node (lf 16980091037) (lf 1044942872669577284) (lf 16980091037) (lf 16980091037)) (node (lf 16040943787) (lf 1099008061383540844) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 778267) (lf 1008911877701107776) (lf 778267) (lf 778267)) (node (lf 15906463885) (lf 7231754255613330292744) (lf 15906463885) (lf 15906463885)) (node (lf 138554908754148) (lf 120952453726244) (lf 138554908754148) (lf 138554908754148)) (lf 981874339434151964)) (node (node (lf 1044936279962468488) (lf 882810539720867852) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120967257) (lf 76969035464716) (lf 8120967257) (lf 8120967257)) (node (lf 9335178535360133824700) (lf 1062957271447273520) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 963862688898400272))))))
set_option maxRecDepth 524288 in
private def p23783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fe38e847e8d171c6c23f46898e3211fa0c2c68903091a1e34381848d0b1a2c0c246818d0a0612327c6810309002e327800a8c9b193400546498c92002a33cc1a9089a11a438687490cf23e0a160c30505810b1618282c4858f0c141634413889e104a1f2c45107c90f9e22883e68737114c1cd439988a60e621b1c33306c50d9e199836686c30ccc1b04467889a119a231c44d08c5119622684649f0b06d47c24f7b861a3dea081c457020511d622a8474865f07041974f5f839a3d7a7b6c1cf1ed93d661868f589e5f133c797431d8c720c727a0c1bd1e810f262b483c89de307447784237862208da11ec3110479105e22b8416852b0c3c14a4299861e0a6214dc30f05350b5e18682d685a30c3416842cf861a0b3a0f6c1cd03d907be0e681ee84b3074412c425d83a209721f7c45907dd0a4e1878292852f0c3c14b4745861a1d12130c1d104c1096e0e8825a84bf074412f4215839e0852194c30b06510cae185832a864f0c2c193447188aa11c27cbc53510e5107e22b841e8837115c20d441988ae106220ec457083911be22a846e88db1154236447388aa11ca17ec1b905f93bbe22c8eee9e2b074478a4ef3861e3bca288c1cd0a213e5625785789f27048c7c8c70f0ce31cec3384f8f9a6e172c69846838d060612359c73b0d653e3629b854898f7082c1674c7798ee31ea7c5c1b906593e2602584cf068d3e1e05c80b7003d3e16226863908cd339e67383cf07b6332a673cce707aa333263bcc7707aa31ca7c1c12d02993e0631a83ff08623ddc7bfc1a91efb1c5c0a6867f8d9a19fa7b7c1b51edd103e09885b30762103a7bdc5bb05a111ae226846a910b100c1ff83f5110914ce299853109293de638787398e761ce27bbc44d035210c42334f75807e00c40324f718ad23dc27b9c135013205b27b8c0f507893dbe226863908ce3c6c18d4f6d8a061252169c30d05a53dae4448ecb076226aa7b4c0eb078d3d9e01880fb1ecb00540324f639ec60f441e58d6a9ec7361c1eb8d689ec3116422a84089ebf00fc0f64f5d88ae11641e044cd899a13243154f5b81d60f127acc5bb05a53d5e63283d118d1195e384865683d3073426281e885ab0c3416a4f55861a16ec16a4f53826e05c27a8c62f0ae2175a04fc1b7013e037211dc31104752ebe18581b9064d14fe11b853b8a7e14ec24a4209839201b410444758c8211d2197c645065d2dee5bd8baf019230625bdc0cb019e2dea36ac7090da93d3e25985f10af13d362f9857a9e9706ec30f8611088a11ca43dc4cf10f53d261ff84669e8f19142394f458c7e17f27a1c64503820cb27a0c0b301b90bf617e8f3f8c7e0cb279ec63306313cee19884a306713b5e2508ed69e73116c22c83468d53191479c407180e2081a06fc7410d51036e06f818b01b53ce622a81c108e93cde79b84a9094a3a8279bcd71094235ca79acf351d16129c7584f358942128c74643c981ea0f22141c30705053cce32986d0863b0c0c18e4f31804e0ce278ec04501760d1a54fc45b1e3a2a7a797c28710f53cb600f88f104aa0a5a795c459022e007c099819e8d3f1d3c34f4f29831a066c06c4f27889a11a40a58f258e1a16de3a486788b6b16dc2da849483d707340f5487b839a21ea791c30b065d3c8625784e89e3f04bc20843a188b602ec1d04f1d80960d1a78dc6c90e271c543894f1985f617e218ec1b506393c5e18685c30a6218aa78ac56901ea09720bac5590af905ce0b9818702e93c4e0e98f1180aa3c3e34786538e86194a786c5370a993c2e0748f09806a3c1e0b280f89e0b18ec2fb4f038e5a1a42780c6f70e9e19b277fc0230192023277ec4ef0a153bee278850a9df30ce477bc50f1deb1b4c396c7350e593bce2ca8119052d1b6636c87410d9d3bc62b385c504bd3bbe2ca811907dd3bb60868587024e169c775c6730e2a1cf2774c5350a993b9e0c581890476188c14c4ee5860e042c2c482850b4e1abc3a78736820716e420d40fd8206004407e4ee388aa11d2288c4c503e60a3402381ec8a1b144423c850c8aa31a5c07c454b8a9618542a84edd88f6135a34bc0e701ca067a300cedd0d2d0e862a083a084730c4411c45ff8bfe1844300469d88b60e8234dc69d0d353b863a086d89dbf001400084bd03b53b763a0871e9db71d0434d4ed9800a000c27882069daf1734287472189e213bc6e3464b8c961c8276ac50f0db21a763a08728846b0c4411a46998d321d0c34e4ed38e821a5a4a8c0eb0201199e3998666822f044c08b801e91e30454088801e865b0c2c196487b809607b2439c45706d20e823a2c2f103720cb22c0c6b90e9e1d1218dc303063515ee2c084850af50a7e43982ad053e23e2439c90f054623c2437c87310f60abc151886e90f721cc4a882a110f521ce156829f055621ca444c40107fe0fcc4444ed1831206440b84e278316064c0b84e17850e0ada0e9c1c503a534ee0e6848b04a607ba69ccd391c2e34ec6b182651c4d34e669c827104c609bc6a14e519ca209c41378d369d9f1864308813705a534ee13382731a753b36694826d1bad385e70b8d399d9a09ac13a8d389d9b354c1348e1c9ca3349c13a8df09c2f351470b826d1ca13b2e76583ff07ea2682765c9b507e62692764c03502013b1e1e683d719d12dde5bb8023004a2fa25bbcb8300522dda762c1b50631) (q (ReplayFast.packedGroup 6 0x42c2c48284a0b306bc0934fd38b0e168a099c10b1fa503ce099816c81df03cc077819e9fa718d40d784051fa5415e3218f0ca0ab06b4174863305560c62829c13705a9414621784011edd413e4de883d07462672826c34d069607f2825c34d06960802824c15d0d2d10462d98410a08f0bfc29580a504491a062af8ff88ccf157c2be40c38cce0352060c12d060a069406181490182031c327c6810ce2047a061c67b0cee19c432780c3023d411601e81dca06f150481b5041846a40fe0cc829a9f83068c0a646b58ce61ad279ecfc102a51d161368bba858f0b1c3a289808e23044414946e18dc21c4261dc0a505ea3d4a3a2c74510792f4621781af207d1d1679e874505e23b3c09b85c90af602940b680e901fe00c42ba8df91876031c5e84f3da082191479e504381d20962820c9bd0c6226f44b58895036616c42178575207f100481ec46720773d1c2eb50399f0e08ea81bc0bb04750b1e46c82c7107940be1b4902ea06b15d467c466f8cde0522819c6850dc940c609e819ea05f184430a902d883a40ae0c9869ca0530acc791901d8c26185480e502585de3d0a80fc74d029d3ede09685b11f6e053a163c2c7130226f47a182ef034a25ac09686450d5211cc21084391372053433b86ff081e101c4d742c791b20b1c41e474b893a0ce2381c1eb05310b1e21981a9058e26043818fe30e1e1c3433885b7203e0bbc6fa4703874626743a585ab0b5e26e40a18369083e40943818f1520551d2e2198631204a0a74814812b025e26e42e285750bae1d2c3568277048e40ae17782d2a05310cc0d486310aea409e0a6874d0bad40961778326858f0b1c4c04679886619e2163c2c711b11b061068238858f20f421981a90c6225ac09685b10cf20e8c4ce82c71292029c360870312ba092416290238d7e19f40a64703856624a2360c96b0b6204b421981a9089a3c8c30986c10cee0532360c6b90d820b14124895c8d830c1435c864f058a04141238296858f04b41d08f6b06be0da410189b9058e1c0c36086bea03f0bbc193829d12520acc44a901f12b940860428222a037077c11b82350c46406a80fc10b02a6031c08f501d83be08ec80dc19905313f7e1778fde9ed702ec7b55019811a405e33186d6a02b1b5c19c50138c961b42808c1bb1fb5403e7a38466a01b12bc2be4fab8b723eaa805c5230a993fee0d484011ff63dda7ccc1b51f3140262419007891e15f2802c67d0d91400e3208ee69fc318ec2918f0c9fbf3f84105832d030e062c7ef4fdd825a3f72800c133026a007a7ffc50704493f761728fdc8d0f04e40b846678cce1a1a7fec46b1ff73e440944ff9896e15f27fbc6630e613fd631e85bb0bf93fce2c6862a9fe3158c3154fef8c860cb27f6c64b0d1d3fae30a823a9fd31b24389846a9fcf16e421d85fc9eab082c7e181931ea93f96175863306353f8e219863106c93f8610586110c2a0b540c98fc29fbf3f0c30e82d49fbb16c41634fdb8c8211ca7ecc6411f453f5e39a86c49f5f18f47d74fd5888a06ec3994fd388d63e440934fa7888618f47d34fd186323e0c0934fcf91e20a627e6c0ad07313f2e2e2841e8a3f147c24a4fc9821e0f9a7e3c5250a9519a611f80a7063619a406a4fc58b7e04ec12b82d69f87082c11c4fc18cf63efe33881228d0716dc3414fbd8a4a3eee273854a9f730dcc1c64fb78bb21d3633f874c9f6b018c06d4f1389ce3c4a208c13108213ece059809e9f6313140f54faf8376111c2394fad888611ca7d5c36908393ea6781850e9f4f07042394fa586d20e827d1c1bb1e793e861b481430b8a10727cfc0b501b919a633486c89f3b02cc11c4f9b9e4a053a7ccc63906363c6c1b2466f8b6e19ba7c1c6730d913dae2a082389e932ed45d983db17753d1e39a870c865f0c2c1974f3d888a11ca798c10d02453cb625684e89e4f061438d4f1f8a6a151a789c5350a9d3be669584a71a6d3bb61ea8c889dcf14947864ee58a6e08da762c0f50ad2097a63dc00d002a040254fc7350bb91d5e1878f2c8eab0cc477c4753910a3daa29fc3110a7d1d460d48f268e9f0094789474987fa3bb23a3cce719a91d0e31a8f488e830aa4772473b861a31ea207c44f081d1cce22a8f4686070c0c79e471588b22a7a279c3311e6101c627980708e13190c2a64703889e3c7a366c18d1dcd11a624f81d2840b072410242078392081a1b2c44d08d10a16183828483bb071c0ee41db838e076a0ecc1c703b10b0e199836485030c1c140424f860a0b0a116c3090459072e0e5824e876f0c0c762431986060c6218bc303062d0ce61988338866b0cd41db4411889e10421cbc453072d1a1636686848d971b3436546b78d9a1ada350c6cd0d4119d636686748cd71b3433541858e2a061233ec7150cf91b8e38a86e28d831c5438146698e2a19a2339c7150ce5002e360800a8d4f1b0435346958d821a52331c6c10cc5196636086588ddb1c2437646618e121982370c7330dc11ab639d86ac8df71cec37d47358e921d1a380c7490e011bce3a486f28d771d2435d464f8e9e193a37fc74f0dfd1bde3a786f68dbf1d3c36f46b98e9e1ae2357c74f0d5d1bae39a86ea8d4b1cd4352465f8e6a197a374c7430dd11a8e3a186a28d131d0434446498e821922378c7410de1183e3ab860e8e3b1d44307471b8eaa183a38cc7530c1d) (ReplayFast.packedGroup 6 0x27a2161c2c3151e022c1da83810bde29cc87083d5150117be532808b05862a3c3a989d30cbe17bc592465f8cbe274e1c08a728cbf01bc3a9849d0bde2cec19c80cb203117be24e865f0bdd0b0e1da8a770a0e43843a984990c4e185c53d85471dfa274c161872f0daa0ce41a68a7294a3115422b86930d22198439680910a1e051c528483390660ec441649d380de126477e8ff71dfd0b0e24c845508b2274c4ec89d700de13bc77e87290e5e3b8433082c306ce2dfc1d183b1135128860b4845508ae2d222f7c45508ae17bc2258147012201bc53b43b59472022c3a98b0f166228d41da838114ad0ed622d84591f1228841a689c9007a008c7ae8a41038e01bc1998b2d093213bc8598649076a1a22587cb0f146a2cc63a9802b093a2cb432a4b0f869a27240428627033a185c0c78457070228f406c8547019220ca32ad0130671022e0458655149a297458783dd14692ca65948a2c965b116422d84bd1f122882594c26d14392c3e52e834907b2291a32ac08b161e19541a490e116520f2c1ec8b4e96532d841e98b40953b116422d84bd1f122a721cbd033072d2c5633686f707cd2a6e22c845b097a3e2454d4aa388b2116c7c48aa2954f116422d8f89154d2c3e0458b6f21c22d145878af9079e0d245aa4b0f810a0cdc1c54aa588b2116c25e89df9f122a92045c08b0ca920c601580910cbf198c80a4655810a0e2a045d0df010a0e3c1a48b0f01162d1432a834d166202140ce845508b2063c22b80d913c6032441883b1105519565988b55010a067422c818f08020fcc1a680d913c603243ee408ba1be277c594806f010a067422c818f08b63e241a68aa101b2276401e80230192015458a86550856197c04549df881a0f2c596910701920d344ef5107810a06740c78b15069a036258ac45508ae441c2188830961f2c3c58a83cb1635441e22a818f032e115c3f6883102e210bc2f88834a20b03a412f4f5d88b2115c1e18f5d002a122c79c51039ef2169a880c16901f943fe0a380fca1fb0afc180475589461d5287dc45708b643e6040850306e543de07490f58abe097a5a4c5f3089529462e4844a8ea729443a990e116912d5e39c85a68ea7115422c845708121d4c5ab50f38a5617da878c29b056d43be01c80fea1db03a407f50eb8abe15fa874c65f0ca9439e17f85fc8a9f189c30b854ea1cb3f5c2eb4f0f9e1e0162871c27b0571438622c845721b9437e2ae8f5ca1bb03ac1e149f79f1227da86dc6310bb943662e2814305a9435e0e681faa1ab1134217856f0e86434e7bc85a2a027404c26b4d3b850e34ec12e482f905e0fea868c0cb0119433e35d82c4a19b2e1c1368b82a19713bc84650458b72105a7a7c0c901252dfe037808c95230b2412f42c380de13bc161420989e20822535c4bd20892966143825c94a70d1c020835c949301bc2778ed5058528c6014802516fd27f64fc826520fe27f2517c4ab145700b40e94a23861a0c2c0b48a2e93db10547b4471b94da168a0b5ca310e36286c13089ed145605ac5114a3f8aba15f20b5ca3f149209b40b58a58947f0f741e88a59147e1574255802d0af63d3c2e48a6b14a5288e10b8a2282d70c34185816b145f17cc180471b952228ba0c2c1850e352a4650d8261152143261308269158d431e255802d06712a461348a2a94fb13c42874a6d8d961cfa535c4f10ea9286e1308a6f143629aa533c0eb1d91286e4f8830d061629f45338a1b02ca0c02533ca6d14cd29f65338a7d14db098c5364a7d952229f450d90c5806a4312548c3d507a22a442f98a88a18b05944a850c39da6076a860c01904b142fe186830f20850986186830f208642fc130830d061e28fc1ea908114b142fe186830f208628c285ec7310d2a074a85dc49f2127424c0e950b98902122c2be50b7804a074a85ad08d03a542ce38f84d6938b2714013802313fd27164e7802b1389194e32e865300a9287e8488a1ea16315741e250af8b961d5284bc06d00de2aa484b8ae4a15b089410f84fb042941ee83d81d2a15704347e990a99dd6048a535d07f14d5429e006801501fd4296186830f0622428e12d82590916428600a81eea13f040417f857ea13b01dc10a509b80da023284cc48903dd425e1868311212b140c0408214a1273fb426b482f87fa101441543fb905e1f8c1fd88389e1f3c3c0e9418588a602b40c25091861e0c44847c4cf009607ba846c6910e5a142a845d0050299421e0379086a11301bc04850878d26198404850858aba15da130c30d061e03d42b4826094bf2604154894e943f287c52f50838932142a840c55f04b52a660368090952f197c3484a1f943e2a5c1328a9920ff0c3c18582b6a0fb1574806507b8d261b5419c507982ce3b2283bc5ef0af517d62fa830089ab1a3c32586910e5a127c285847b09a941d61f48f5aa0e700c4838c0eb01fd287e186830f2086287a837c55d1ed141b635786c2a0d700b463f4ff1839e073411b45678ace3fc22ecc5b10bb11b0600f8f870d8141a60c5869c80f701ec039838ca07b18c481e40b1815e02c400f4fad8c7a3eb2833c12d0b620b12832c44320c91cce0e08732a0cb18f429582f70bf9418e2c9829aa0c306fc771505f85f20cb282ec433029d416e35986bc9e8f3d1c2ee4fb785ca3eda7cdc1a9025e109c7cd846682670aa409942858552))) (q (ReplayFast.packedGroup 6 0x3b64287516189e2142c76cc7290e623b6c34a8ed903a5457e078911e8d471a8c34781d2a2bb069c175830282ef00a40bb909aa19b06dc06e41798052023c0bbca9703a5054e8668b9a82a305440bb8152825310842fe4125825205e40924471880e11c28adc17d0299456612382769e4b10cc7028f2502a5455e31a83a31ff945563188678a2a73e2478e8234a2a318dc7e8514fa29e0abc15187d6a29f205c15087e2a29b217c8a5c2af125145268a482af054621c28a4c95d054222528a3c879055e26028a2c85f056224328a1c85f121a0a9447b4fd1835a3f428a0cec5053544fe42f892907fa246289ec85f0802248a89dc43f0bed44e602581ea83db011c0f6513783be0ada89ac9290ae224aa300c60109ad0a1631b81ad050944ce4b983a312f944c60d68a6d863229b42d3512f8ae6100c67a512d821a042c4ab512ba24e44a620183ff1121449e4de8401112944962b890d308d50b1e16389c2a24715c431781ab224342a42d1511f8596097a88ec1af080a042c31a910ca213187430a9108a23715cc13c51198c5e15c42d151178196302a88acf4d0725444e60380c71749444631a81af080a11aa25cc33b0971443e6c282671a7941b62bd84b88d331a640ed41ed851a07b23aac0270ea93fa60da8fe8850b0a148368318a20f06b4883510d9f2611aa885c17d0291442622185f6a20f10147f44f859f0a3c6c1db4fe98c723fa41db5103837a3c8a79ec1a31e794366881846aa1ab19845bf4093812611aa5abc5890b4d024e387858916ad023e0498003011d3cce01380551e6613ca868c0b3046942ce15682ab112942be4c18571130142ae1188542a0f711ec8415067897a135c38f87251da61b5476f8338a0cb12f426b505f87fa42aa360cff10d813ff60d78ffc93fb09844fe505d80560ce2598c62f16613d3e0118f4ea06b126426b5033835241725e8c63117a119a60d88668a06310d481a467985c619e2574c4bf15d129de0d48a769113221444450218052074a80ac4991df91d0e22687429fcb190c791439b822a0e6a7f1c02508d128c60168a309fa70b948334fab8b7641927afc1a71fc938160d48fe2839310fc7d54071839201c21dbc639076d326e0c3819301b931266248c9b0f620b743c34c9b85be0bac3bc4c498f521ef4172877a97b712742794bb580da13c41034b8189260d1400f4b49897e13043154b378372417a598c3ff21a92cb62c48282964b082c86c4b2180ee01cc11c46e186ca1b841cc4b0f870a036a582c13908352bc60dd846e95db16f409c83b90882106a27ec4fd06e52ba627a84ad09292b16022819e8737079414c40ad815a14bc1cd4abf957e2b1406480cf183d2b165c080cb17692afe7028bdb018e312255dcc9f04d2319a553c0ff02dd2a9625e81da954733941368c9a9543328c1368cfc953b159c12f4a9b88b602d40cf4a8f835a048a53dc1cd099e16d253bc42708cd29960d381b1035a1f42530c44d08a226aa52bc401086233ba528c3b1085633a2444c889112622241fb89aa947b092413b45398a72125251cc43906d240bc23981870316107430e869c88e307043228470946b185430e85f69453115c8184a25837e03724fbc1a9029927be0d4814e93d300c407f49d99fa6275e37b87368d17059c07e45538aa61a2a4e9c0e908fd1a2e25e8f611545154e25e89d3154e437c2a9868b079a2a6a4e9c4bd09a20f3c4e9868a8aa712f426890df0d160f2c0038aa50706154a4e9d0e103891a2e22c845b1f122a822a9c45908b627da2a7c1f11ebd11fe01a80fe881b10bc4ca41c5800e1d4c4f78b2d143a127c0e28a57070a28d401683390da2192c199c49f09ad07163a98a1d093e001c4f7854f081a29740e28a3906f20df451a8a4d005a42ba0e2ca1d038a10343a9849f0a9e2cb452e855306661a2c325847f09a5153e27784f1147243ec512440d881a153a4e5c45f075910362838a1d000e27bc3a986270c2e115422b874b146a0e0c5268379147210342a38a3d1366117c1a48a468e97127c2aac02d20f511fe23f872d0ade14222a9c45908ae154c2aa8a41079228b232fc0a501f9022e09180679f060c62003c00721f6019c04583770e96197c530474b805629ca32fca7b06ee1d4c539874b0dae198c84d80cb14c9153e86f8a40876b006408043b38032003c07f4091807a1d3a033c00721f640840148753093e019c36b83390769019e22b800708b613e41b9801900ce003c1d980290cc602440a380f914510ed6003837715760ece0148753093e001c22b845b05861a4c33086d5011613e41bb83730672019c8688aec8117001c87d9020800f1d4c04583b5000e00a41d9865f05861a4c330854f164201bc04680cb166d20ce0a380908a9f1d4c24f802905861a3c325854f153a135a32fc08b076a001c1d980290ea6127c55f8ac50586153e277806f14a10ece1c080290ea6127c87082c30d261b542a78339076517be07480f8858700a4234400781160ed4161802b000e153c870838107672bc455d8085033a063c57680dd0196197a003c7530c4e185c2a48023005643842f7800715e20d344ec4007906612640158007000600145748a9b09de142c3948ee10d120ecc1b34833831e067404280dd004620cc1a689d69067008c32f80cb069a272a32fc45908ae20ca2f7cb05069a) (q (ReplayFast.packedGroup 6 0x33cc5d3889107fe22524bec97d047e250a4c0c83d130208fc4a44ba799e607cc0fb829d09a248b427392110566224444a809306962f8c5d387e0812718d404981b308d61c3c39c8b5710e1024e31a87d10fae06a4049521189ce33cc9168878a24f208c8e787f090f321e43f0823f10d13a9e1738a6c99e7139c6798403224d33ce2738cf303e607dc14e922d0c2a4844159809d247a0cb417d834b1d4d48f6311818703120c7c1f782211e2a483a91dc221065a01dc0c3920ea423188c679922d0c52189c0e1809d01460cfc1a29221003e02f408b80ef07dd33ce444834b19e53a9e753923917c62e9e0678ba699e703f46794dc3856e185431486270c3a2d2431181cf09fe01dc901849504a6483c0c890f09b4f370c1148da6a3633c8c0c48298974f2f5c9088ba69d4f3a1c75392111af9451e18091b1056d2f8e5f180cf228d48e641e92378fe220fc7a88814a46b26f44e1843311b148ce41c884108661fca918c09722b5211e42482a7108d48be1248f7ca45b018c8fb522b8a56225a88fc19f22de447a914d1b5133d403e219900ea2df18a431380ed22dd439e46989bf1ea2256a223c61d0c2a111c8734f9f837e3e7a913c29703e20a6a912c02d1999488e311829703de07ea910c48d0922150a18cc6370631487e71e82691b0938866ac8e2104da39f290ec40507fa26a290dc4c7068d481e2669206a3e747cc4b082e11179486631a863712f9485e4de889511b246fc4e1521584da3292536c63714d9483e30e821705a6480a8a3cd931d3212ac90750b3a166451a8bfc871054e21e252fd17f14bd44c631b913099e73334679921118cd484e6a78e671cae48462528554a41f2f8c6c980911b6548362c3858912ad482e0da81a9035e2122904ce9b04da38aa878c1f321e1481e4c1920585da22f2901c4ff0429480670b81fc9f0b12047c251ff930622f41728960a3fb068c3378149021a16dc4bb86c50c6e473a45cc2db05ce0ba445c51fb8446089417a8214a3f3073c11151f78142036a8dec2d304293e162418542946b3e141db84210d8e28d439c91bc9e67128c79951f5834e0b9c8e79005029147ce17382db116d133617382e911b507be314861d0c4e18540f740758c52189c039c07500e6067a0f7c4cd03dd47c60ea822ca3df04647c9829aa3db064c16b51db8ae633128dec56d0b49456e0c491bc8bb30ac48ad45818b0217628adc40322b53d460d1862f23b516be2d7842d025e3d428cfc5710c6a467a8f5c04d024d47a60c48296a3cf10148df51e5821616240d78571223a033c8b551e38e1a05f42db814aa05304342c38403055e40a2854d0a90b4d477e31791dea3c3100c81451df8346477620191db8ade47125e0c10b178147660d18122a34b100c8d251d78c2a3e8a7c0c61d0c2a17e41c385fa8c0b18140be8f80a3ab11748944fbf82163efa820c1cf039a074482051d38dc61b228e8c0e920f1473e0d382e7063147361dc856aa32f10bc8cb516d855a45b28e5c3870a95093e0858a3d0492093c35551c98916123c2a151c78872106a8adc1ad05d610d418186c70d9219c433e915a9ea305343a6c74d1ea147160858589224114f631c82ab0a793c4678885a4a38715e469c51c1852e0a5408a81eaa37f18c421991a8a37b066406e51b18c3a188c12991b105351c6e15890550ae21c6a29ec2e70a7946ee17080c09ef33de414051b9830e0cb2813c435204d46d631791b4a36f07bc0fc51b58352469a8d9c12d05c205328d8c19105ad46be1b48416966306bc5984bc19782048a8d2c10b234946b60e681d1052946ae7bc85a4a34f0bb48d351a98346119c387870d0ce216dc8add15b0245469e2198571233f467c2335023886a3df67e982e5025a408a788c0251e223f8a29ec1af0c0a10c47bb817d1ef914e629e8538a34b162481451a38556022a775ceeb151d43461f886a8811706b404550298ae64482045c2e701153e4e0e8856909291b36159902903be1b32302c401035e3e4c7bb45a9839e073486845a58b5218142d251a1817a067a8cfc70f0e1a1ce439a85a30c123d428cec6b50505466e2d7812f204d46660868fd0a01f403c2ec51878e721cd48c351078562441a8c3c571230d465e1748f84953f18bc82a82e90ae22a7a28ec4e30a3946560d78b310ade18245e84281880a18d4235424f8d5e1ae41408229049d464e7c98464a21b10c40d582af0c6a1d440638ffa8ea30abc20286350ea2443228ec51d0a9527de08c829a82430bb470284330e1e1c3433885b7024205f44fb4f2585da3c9286dd00f21b53d1e31a85711e8d0f9608783e49e8f10cc70282ed1e8d464602681fca31f06bc235870d0b6e44347fe817d018e05227bfcf7f06c946360ef81faa31704b43374aa39546318a8c4c12d021a19ba8c3c5d50c12168a5e0c6730e7a2d5a5d4cba904da2f028c2c631085e119a8c1c43908d946060c3841aa2ff0ac4152895c9e03091c7ac4aa79e02049a09ac019026a2a9a3a8c17d0ea145f60858b2ca2f7107420b813d078945e67c18a8ea2ef161c1f34aa1954231aa337c1a30cde048a8bac43b08393c3e0128f0ea2e70cfc2a14067835a0b9c0338124a2e323c414b916f81e2067a54fca9f0d8945b61738f84a2d7101431a9169824e3bac2d1516782320a628b2c6710249430e861868ca2c7) (ReplayFast.packedGroup 6 0x2094201896710f111ae53289b8873726044de832f1ba63d0a127c093049e021430a839b166e11ac19482d905de0bec5e049bb855e101431a8f9b234e48a48d489bb084246ba5f1c6350fe2469c41f446b8c2a0e6c59b824f08ba0a741598be303663e8423583a3109a21c444085891f7e18d48d3889705f63e042b690d31eed11ae1cd8be3053a0acc7d0824f07fe18540d98b370c6a11ac3878739109a21c48d38589112e168c17d856d1f013e860d98615166e093c31a861d223e033c1d18a77234a22c253bc405036618d409286710e1e29dc23384211f420bec86c4fa1836618d420291a7089a48a44af89bb02163e848dd896ca23f447488688b0a217447488688a697c70e6c127922d0fc20acc14e8615166e18d420281af246e205417d8f810ada47121cdc24f245a21e45f180a5073525de171896087370abc0d784050c6a02143ea88bd12ee0e6a5f1c0a517c5370e293849497c748b443c81af049e101431a8085104a2f8a0f7c20103f600fc0f74da78e6a174a4bbc977019e3fea4bbc1af080a18d430e8615231e25dc3a847d5847e1f54455494f9b4e253a5f1c8231373449c3f886c901160b9c33e910a92ef108416c86278a5617f21cdc635117a469c4c1424f80ea093c7e38894849f0294049824f0c4e06bc22e8075010a1854311864f053a0ca4791914905de0bec0c4839b12ee488a327c1af08ba1134916861d0c2a40cc17d8329065a0acc0c38be31b86413c06780c50392252446c895d13720c24085812f0c9d370e6e188d897c711744448343067e150c8e48f8509ea15f45f14dc385f6370c21090d98a563d12819c1af08ba270c46c82ed1e4a485c8278fbf867e22226e1c1af179b11948f191928c4f01d47e3922d1079093e03a922d1f8e2602049cfc700eb139c30a809300ea3c8c0c481a106520bec17782d9065e2cdc04286230c4e22444de82af128625a446989bf025a15c42d88149049e19ec4ad86ad22b20a5a313c615012601d419482fb05de0b6459b80850c4e2f063a682af14691d364268875112e04b421985b10e9a40ca51ac0fd0ae615ec65b46278c2a024c03a8f230312068419482fb05de0b641978b37097e188c3139149052e25de123896b13862364408d2351ef9189e31382971d8a485c38dc3f11dde2222313d21710222222223c3f11dde0fea03ad22d09ce260403a8161855e21e2094c6350b0e0fe486c4075a45a024c2738981025201d426880a510f206ac4c0816112ee101c07e8403196505861fe8dc280eb139c43c84bf09a225f42028f7912ee01d427a917280eb139c268887912fa10147bc8977097e188c223839b02323bcc19f8543239213fc110807502c2070a03ac6290c4e01d405e911e888f029431a84050356111c5e0894e888f08fc8da88ab05ce451a094d22d104a04a2153c09d003d04a60498623054e46b41cd8447025248b427388791302024c38d882d080e0d2c20192128e3726046da8823035a40a2094c0930c460a9c1cd91ad245a139c4be8129088f48445744129a45a139c43c8981104610142738db5097e13440948587105a0cfc2a184ff04420b641db8a350d8e20fc39c85710b4904a60d784050c3a18542d391310e361cf416c883f0e2604a2153d22d09ce21e44c08615054e25f48f5922d09ce21e4411922d09ce024c4c082a712fa12fc268844707fa20b4408c353068a46da223c8150b1236d438d883f088e2f32153c4e71b6a12fc2688823054e13d44088542854f06bc202861d0c2a20542c482a71f7e1c6c16c870f107e04a60948466a42346b404e80a30ead47d607a83c6904b47d441282af0fb547d615582ad0fc546d611f81b11262252c8da88aaa3d70e1c1a7846ca36b0bac153c589054e29b28c5c67323d533ce2558554902320442028cf290230ac41548810a3130bec7a2514794da28d42c4892ea1e30ba417387f4a15f061c2394093869e024a753c891109a46d444b4dd386260b6417d831f058d370e08681230ce61cf42b985a49b6b18dc4114da7847e24c25e6c7f1179a208a41dc83b0fbe204c7a887ee97c7187430a8f1881270294049482b83763b8a049c4e701261aa4049861510560e1c236482b905648b45d3c87908062602415d22d10f22e9c916898103e60a740428623056e20ac11f88bd09ca370c11082d917c60bdc4b0812d0cde47f40828eef1d8a43c25f1d0af228e15e46e982291b6920ae9168981053a021449c882b11552e9e9168ba710f12f360d38ea6974f48b44c0829d010a259e41187f1105718dc3eac08b02fa47d2049c1f303ee0a7425f84d1010a48b430e8615174e151410e821b09ea150c90882b3065a061c16a833f1112024a1fdc82f07f622441fc87dc81271f544158891112a024c067884d10ea0b845e6482b9056259c4d4912d11a625a422891ba92cf11347bc912d119646ec4b3482b94c244b446c91bb12d51f5641587d90faa1f441708da69057462c5f187ef103620ac170918897c72f8c416518b902e1fcc40f810b05c2462a908cba70a8a48b44c0897d2422101443c523d92ee20b2908c545053a484443c497d92fa20da908c545097e13d42a184d124223de419f8977927e08fc4bb4f798c6a06bc3a48587019e3de42d352118a8a12fc27a854309a233ce5f1833f10592f8e31a81af0b0e04348544ba789ce)))) (q (q (ReplayFast.packedGroup 6 0xba44bb4075a45a18540338b3710f2022c4be898100ea2f0485991e50cde187409b82f520a60b4c0e7825104a606040b980ff00620894574824fa40208020c0d22d0c2a019c59b8879011625f44c08075178242cc17a8571080a18d40d5842108ce1c3c38687390e6a44643048fff0ba5022e033808b02430bfc30e86150892189a045c067245a185459b8981104a022c7d1897c8117185459b883f10f210148cb882280cf48b430e86150c46048403382b306523c8c19782d905de0bec0d0818703120a5c1238ec50116060444a88910c6a1d34065884d10ea19e444b41818302236446d88b711a615c42d88405207a1084212841b119d06060c0824f12d226fc7be85af0842106c4d9424f855e18d4202918f01960e8c4dd418192d620444e1408b888e022c44a87d10fb21f9444885710b6210cc81e408b8302022c41f864f106d06063f987f50fde0abc8cf8421084a106c3f6408b903e21049198f7c80cf01d4916898110f2022c0c082af00ce22f407e8403050214ac8848fab08862584163842b049e25e2163c1ab23662fdc33d80c722c90a06157897d24323fec067910c80cf48b443c898101160abc31b823f1156100c03380c70fa906069168879011606ac4c08bc1240e060445e864f0b5e3e044be4181847e1764455414d886a0532045d22d10f226042968db5104a449c41187f1101a1b1c36182e70d5a1ce434f84030ae6446c045806708d616940c0804d09a2127c0fe817723e1093e51c8f00824348b4296812105b2093c17782fb05020b1c2c08871060e1624151884d10ea225c12485b10c5e0fea2c0c1ab0b0222c44af864f0b5e256c6e989588c9f0abc8f345818a5a0c1c15485890b02236c45b862f049216c48be86b10d661aec38c817f05891606154854323be25b22a1c10b0552092409691bb22fa182c86786b0858f22544ae81ab06262364163896b13860704124881085030a043f043fb9fa61af435d86b30e3a060c59642818502100c8a792388503225440b87f3103e21040d182492045093e09082d9245a260443c866f0502150c17b824f07e210144be844307f5093e0d5810b0552093c091866d0d5e45f412489608a870adc9168879130219bc1548a34850348b4140887887f7185423642858b023f72090c075245a04847a1898110f219bc15b82851e8621e415480fd17da032c6574285a45a3d0c140d0d3130219bc1548589021636d48f0424f8b120aa453684d102160aa48a88285009a075412741ef86861252090c0750c2a089433981ef053a1cf419681a102420a0444884f50a8614ac873428187f601d4112867303de0a7439e8615065a0684090861d0c6a0a04295864f109a225c8ea91a68c9f0e8c0678a7711b6479445842818c2a0cb40d08075043e080c1128507050221347a3922a850318d40f7829d0a5a1014140870b0d3e442c053822d03aa46447fe43fb80ea089433981ef053a1cf430a832d034204840c384f5245a193c44883fb1026042c41d81230cda1abc8be824704923d6440d464f80ea089433981ef053a1cf430a832d0342048427a852b245a07bc14e83fb17c5048627a922d112a20f44de864f0242150e7df85431111048606580c70a5626f446c812113850fee1fd873f0a870d0c2a1473d8ce60adc0f7467380ea0894916873d0a56185411284f509a212fc339832d03420ca414e8543072a187440c833f129e22fc06788891d4e3de453b88ca929f224490e90e6917f22240948ea7223a255a40cc2250c2a13d426884bf0ce60cb40d08329053a150c39f8be310751cf630a922d00ea089426884ad0ce60ca40fb829d0a561cf239fc33f07f51cf644a883d137a40cc06380cb174a2f2c13a826917ba43ac5df4673930225f443c920b0c6a101433782a902162d5c39e873f0e2619cc365828120b2033c893466f929e20522fdcc79045232021cdc2e105c622fa127c2b703fd024e17685ae80eb024c052866f049e02149168615073620644b380d100ea0bec1948f43065a0a741598891030e17ea03ac819245a093c1cd807513723d0c3998f4d070603f42b98cfd19aa1d2c63749b99032093c7d0889092cf2064916824f12ce20dc19786a905660fc44dc87e092cf2064916824f1e21206630a922d049e0e6c042861d12fa21e479e881912cd3cf69168879049e25f41cd808512ce100c5e0920703561f5445e85af1f011d06085874116ae075439e918b03f93c068e48f850af919be052824f010a48b430a839b1f3619bc17d83291e860cb414e82b3112206840c38f110bf7100c469895b021617ec09186070cda46ec35789691e0245f2788c2fb1e8620da2fdc10b0c3a18548e281230ada19b42fd86af084245f41358f3c8cdf48b4127861507363e6c042861d12fa21e4337881988863eac29585fd05b2206415787d5117a258409691fd080e11b23eac2af0c6e1f52337d22d049e25f430a839b1f36021430e882508863eac29585fd22120b642b6866f10330fc4236466f90f2434c6da846b0fd6206409681490cde19ec08486710d5a1ce40928f1104f1434e0d681a30fd53e86916824f0736100c127922d07360abc46989bf1ea2256c1598a349f3748b4127839b01fa15cc2bd8ce49f0325e46e9c43901fa15ec8184bc1930608fc4a549b9865e0a7491c4967a45a093c1cd808510f2) (q (ReplayFast.packedGroup 6 0x2c0c1ed8b5b07ba0f545b38a5516960fa407583c3082a22cc1c64045874e011406c837f146d03661bf8362808b1b641d3804501b20d8e0f78363075607ba06cca0115ce151c36d86e90d9e0d444e840458db20e9c0f7837b13ba2bdc1e98aef146603ac500845308a2113450b83e920ea0f0c245836906a220a44c381bf01b201141a349dd89360f74506802b06721b44374835113c11b661d381ef13ba1b641bd89e715e60f745a946d989360e2c36c83db14022b9c2a386db0dd21b3c1e789d114662bbc01889510882111437349dd870e0dfc4ee89e787b60f6457b49dd95e60d8c58946d995e6282436c8b12874f0e9c4f3838506ee0d245048b130a8e1b6c37486cf069a27724f0ca0d13c21b3e229844d0d9d279e1d3834916b50e9e0f78453089a27b41ec8b6707060dd45098b1f0a8e1b6c37483a701920d344f349ed870a0e041bb81ef08a611341ec8a0d1632151c36d86e9074e03241a689e0931f0f6452246ef89f21252367c0c9074d0d8e24d8453089a0d8c54b833886c7114c227844d00060d8c36786da8db300ac2a386d906710eae24d86ef140600ac1d58a7706710eae1d58abc8ddf087453a827515b90eae229844d01960eaa373c453089e114422689a1067e263a269c0952199125e2778ed512e50e96229844d074a1ba4376872b0e4a142c286847b0ae2134a1b0c33b06c10d9e770836686c327b424b86e706c20dec573436194e212b41b08afe8dcf27b424b8453089a2c0c3778a7f0dce0e9253fcee112e60df457346ef892e07bc5008a3314e2121450b802908a611341d386ef0cc6426c13a8aab04da2b6c56480e9152129262ba8a4894b713c47d449ed892e07bc57b89ed07b22bca4f6caf713da0f4c5774a3794e22b9c1b0c453089e11341d286e70dda3b84392836113e711ec19949ed890a41d4519449783de125c52d46cf8dd20e9224bc1ef090a125c59689ed00560f6c1ea83390d9e3b842a38a7f14ea2a1420a83e9078127b60f783d503de2cb44f98453089a0e94242849708a6113c37386e91dc21b4419c800306c628dc4f6837d20ea2c322a3c453089e151a51bc37d146d296e24283d507b60f745a98b4320ea292a508c453089e105458e84f30d9e3b844b9836316e201bc1c38a1093db0f6c1ee8b53167e27b458940d781ae2a6a50bc0cb157101e603c801e936701dc00f41ef83de296a4b9c453089e13bc1b0454780de0d8a0f7ca93160e07bc59185470dce114c22683a48a8f114c2278ee106c20d8c277806f16e60e1450b41ef95262c1c1ba81ee86db03ac00f41ef98662db45498b0708a61144226836d06de0da42a387bf130e25cc5af83cb169a0ee419d81ee92e72a4c1a48b068a8f2db45498b07007226cc1aa89b307e21ccc306845302f6060c3038547202225cc440899d18f30ac4890454792a203ec073841b0206184430e8547118a10d44cf49b388da2bc4237861112a246021b6cb6d15262c1c01c836d13662d7c578895107962d324d9c36d08a6113c22889b3130b101c4c249b398662a4c583835506da113c228840718f2268a1b6cc3316da2a4c5838453089e114422689a1131e0db464683550a9626ca646c03916be0f2c5a680eb17023da2640c64108d931e63208f1e98672a4c1bb8b06952733cc54946eb8dd61a42596c453089a2cb2615c63f06510d9e27783668a3f12ac0e945158a2a147a60fcc5f04da32625fbcc0d04da30aa5f1c56704b515862b285610c552f8616186910d4a09025e3c537177f190c5abc5250a992cb68638a9794ee0e92351c6a3048129de37586d294db156c2ac862a88c718c421785750b6240ec2314a678a32370a20fc58707fa169a1dfc10d07fa45da18ec2b1063901661df841e80af01640008056946b23ac401823f121927be27c8372937315cc4dc49bb80ea0e424dcc575125908f60e6823c863706c418d4983952e2a624bcc44515e11fbe3f78c8e92ef0ba431990e520a925ae30e86110a91259e26f84e30b69257e08c8eef102245024acc0a502e5253e30e86110a99236e15e8294919f227448882e511f922fe16f88da807f08c401f44ff8c62260a264c4ff09911cfe255873e9167059c53346bb8a0e1aea427c1ab21a5211e2dc917490770aa48be481b8a5e3f3240cc4a52041204e2ca91669023133c89c439788a60e5a3fac63508cd1fbe64483db19291fb61c182248e8f47bc77741eb8e8e339c1e68cec807f00fc0f547d598de0f5463246798cf232523e8c3f7122d132626490aa8edb06bc8c9474d893e3b0a39fc4a3093a366a39ec49f094a12ac74f41eb899207aa38ecef9095212ac7004719971a2e4c1ea8b9a8e17240416e88a08d870f341ed8be08d7b15a48fa46bb89463cda35ac2a92389174e2e982b1108d1ace0da81ad0ed91ac667483d5199d1a7e60f8e0d1a5e36ec24f81768cf737f46798d2e8cf33bb46464673898e102204bc20d012e088a313c6b5023d174e45982a5109d16be075856a898f131c8b945818c6a4492266cbc1099a4812162cb2d02fa0b12235c22305920892224c6bf019619f44f7444788860e4a033cfbd00cd0fee61980c7178d0b1e29291f88503073c10f412185da209a045c2af07fa161c086912280eb4254111406780ce048403391d7245a18540338b3710f2022c4c0897d178242cc03a91950303) (ReplayFast.packedGroup 6 0xbec615460b8a4a088a0c1c2e30305181e4fe89f08a930e2c4f783928a8f307c66a423d839e08f223cceef10f50d86408881284c30c4432085370c55081655b8a1f0a92181c4e7803d04c22b1c1b08b010a8e2aa4278847914de129401281d30d1a3b6c7698205049207622a4c261158e2adc2a3847906c20c343148619061e0c442a48937049224c2303cab70a8e11e418683110c1607dc30388e08c1729bc1308ac704ca2b52303c54704c22b1c55b8479061e0c4412488de8ba7031c046454786220c3484a8ae506c22c042a389ff09de29bc2adc4a5211a20622acd0d50d25151e537821721922b621b0c361219229ba1b0cab7143e2b6410c8aa908f2151c4e7803d043a27fc4e2836114dd151e1a98ad915fa08744ff8a6f00520b0c34986610a5627fc84b830d061620cc1804479943e08a45544451835a06c43ef443b8d8e1bec1df43b9810a0e4a0bbca8b08761d4c6798af9069a278c7f186910e5a05dc1bc8b1b202a0ee221dccf306962be220cc72d1df505de507817713c6106457c8359000d10660bb89e3141e10645b790df168a0f34003835b16a910661ea8a4d21c22d121ddd01909e505de50780291586031c0bb8b1b00de02341dd865282ef43ec55881770956129457c837716d1103e11483608777116422d803d13bd0ee61c28b68860718cc15683030d8e461c36243718c62436a1b0c06d06c211e423b8699040d0d860e983450d1a11ec76d8206868b430c0e94183854609242d8857103061aac51e42c5837611d20c1c6af0d720b120bfc429081d05ee38086f8808b114c0228371089e05fc1dc8451130901160bf83f107720dc4022856d0c1a114c0bd81830c0e114421c8733080e25bc4c58c7910f905fe1dc8045068a05fc21c843b096e11bc0c390850a8d05fe02283b906e2182c229844f02fe05ec30383bb0d5225c42b6844306c10d161dc86a906e201142b6860b08a6113c0bf817b0c0e0d144b883bb08320d864ca844506c2230a20cc44307710eee2298371089e0ee4236864113210d161dc80450832121c25984af0ab6174c0c386cf08da151c308841d0ab20eec1c9835d068a01e2367c4390771174e2e983b88ab70ee42ad85d3887211ba2adc045083212bc1b8845307721b3c1ae804d0d5222ec22888c10ada18340bd81830c0e061c425855b1dde174c463840322d1156e22883b90d9e0dc422988c1077610e40228419095e0ee41ae80410966121c2368611083a01e41c94559877210ec3548371008a15b4305845302fe05ec303845112de0d844c6441987721b3c21d86a906e20114305845302fe05ec3038451083215644b7855b11811b3e21e8af08ab726342b683608ab301142ac855d0ab60ee41f78191238d10661dc8419087718f421d846c8a8f106c308846c8a2f10ec08143b988a211342298371130e145c022860d02f6060c30389990afa15b42af887f0a8e1b3a0a0c141077101e601780788d9f100c890457785f23fba2a3c29d05523bcc4a9451786e2011425984af08a611342a58996874f407c2eb4371874e0dc4022902f0bd215ea260c1bd064d0e9e2278451089a0e9c22883710c82113c19f89a2883315dc02244178d9641521d3c33f13410dc619f83a708323ebc20b8419074e110c19f8371074e10642608733089e060c3038451147225d48d188828983113c22883f1080611b421d8882883315ec0224417889e114451c88c8874f01142bd844f089a114419f89a1008a10fc227844d08a226842dc836922f6157420b4371867e298419f844f08a228e44d2436185d6409a0f7c487092615da06cc4b30ddd01161d380d90a2e460c260851701b20e9c022836103de18442a38af108de061c20e841b06860d1420c837106960e94527454781b210e428b44c18a2e03642298451098228e44c544c18a2e03641d381ef08a611442a3856f098211b4771843b031621cc4c644c183de15bc28b80d908a6114431e84c08a8f145c06c83a70c2a460a28bc1ef08a211342a3833f0ae626aa1dcc13d003d0dc61dd83b9082a12541b8801f0072263c525441988320f6c1ec83cf15ee1054577441995e60f541ee8b3f082a2d4a1e1c36f087e145c1c440d9874e113c22886e701b20f0c1d589a68787114422780d90d9e07ba06cc1ef08a6113c19f80d9074e1b9c1d5c63d088611b21d3c1ef089e11341d383ab008a07bc1e1804503de0d3c1a4835115fe279425383dd14222d8a20bc4170832187481545c182863f2a2a3c1ef089a114c2b98998898328e44c643a7880e07bc2278451074e15cc4d243a7880e0e9c0f785471472114c22884c08a8f18f421d90af108d0ed62de85c109290e9e1da836908a2151c22983a7089a261c399896f07e201144c5887d05621b6a2a3c6d9076a0da4229844d080e26621dac3a7076a151a36dc60d02f6060c30390a88db315cc0f7454788a2113c22689a10e6625d41f88045134a113c228860d0306181c44182b11dd6169a1d3c1ef089e114422683a70a8e268422189a70d9f15bc4d2454788a61144226843906d2261a260c98b0ade26321e1c349069e2bfc1ea8b46874f0e9c1dac1ef089e113420383ab8ae626d21d3c1ef08a6113421c843f06d215d44cd43a58026007407d437f801e0ed21b1c4c10b1a125206cc9930ade2652022c1ef09360e940f783a7008a))) (q (q (ReplayFast.packedGroup 6 0x1fc0cf40eb987239dc7378e7f0752127453b905c81c30bb44b140699256107417588ce80432c54093400580060d341a88069000a081c82e400580d2008419c808f000a364c63683cd01d63632002c00501c20f3419880eb18a62fa425e84d70e461cb4199433580c6217a199d01506fa3182198cc650d163022070c3311a12302c63384bd01d603a426b8d871a7e1c7c2ab868909de0df46bb408f811e319c6c780eb1ec5023e1e683d71b1203ac634406981c235c46b38d6b1a0612f426b871f0e4a1c8c37886610dda1cb40478c0300d235b47b180eb18bd023e06583ad011e420c80a850d08ba117c1f9814708fa35942e48d6d0896102c20a83351ad1081e10386d11a1e192c8324069a02a0df46b240218da21b4c325872d09ae137423d84bd1a12343c2cc8509116a3442001c0690042143c103849d0aaa0ccc1eb8003181a342c03c90670452347a001c02106660f6c1e6850f00d212742aa820710663cec001882917fa30446048be9097a0f1c83784d7180a102c1b3871e9053008419983cd0a1e01a424e855500f220a427890830e523b6c76980ad1a0e22cc6294829a0f23152287c069004212742878d0f097a135c39286d520ba303c03c8d230452419a287c0690e960082199c35100d2008424e83331b2636cc01684bd21250cce24e83510aaa081c6848c0b20ce08a403c8d1c840f1274419905c804301a41a680211b5e12f41038dcd00f231146b8824586663fb4161420780d20d340108daf097a0d4c1148d710e7a026e199871f0e4e3b4c34a8edf03a501e60e78041005e26ca010c02100d212641a9854b069a0d4404d84bd09ae1c9439186ed0e5a081c0e78d6b00f240546b2420780d2008404d8499097a135c38f8edb1da602b41a68d18815b08a42788aa50012081a03cc34d1ace010403c8c031df6032c68c83ad0102117400f80612279026e1a68d02804301a424c802100f6074a010c041069a01a4010802f015a31cc122801f013603e2122c02f039e3c1c11040ad869a12f4199871f0e463b4c3968edf202a08a405681cf20d63c2411040ad805e010403c801f00ee371a010c499015a0b0c0e98c13004212f4199871f0e463b4c3968edf202a08a461e88bb182902b624c807b8d2220a43474069869a0d4c03d873d0a1e15547448dad15f62bfc74f8c43019601a440c81790d261a4486586ed0d4a1cb41d48243048a143405691d322b9143e1a6835300f6010401788c1003e073c28748c180ee143e4608dad1d3e143c6e548c18e7a155203dc34d06a20d4c460807b118602742a5838d0102231c0318a25227a23ac6d882291ba1231e463880d0e0221a42018948918f34841148d0c80f70d3403d88c29183230405b88c386a60d341a880411ade36441e683db1b1631ac6ce855d00620db40e78487213e0882460c34d06a20d4c0208235039e35bc6c883cd1b1631ac106836c8e031c0475248bb839e020400f48b58b9215ea441c02b0672405c01580cb213501ae247806a90ff062c11d487d87fe20da1dec34302260fbc1de849490e7157406c409981320dfa425c6a91245211e1128077044120ce36886d31053192c396907b09ad1c060658c4e8df7148c11046f9902221ec7b58ef31f111bbe61a8e6517c2353a32dc3a3110119267628ef2862b0ff40868aa7077d09fe2b78e6884fb148431d8f8c845716544fb41dd882a1af2035c20f0a7d01a640c86910d4a1a4c330868d1da6129401480cb02f2023412182450ab60024034806b0456069c18a847b09da077413e827f1e4d147e23c8f88878f157420a83c6849b09b413a8c96841333141348ca6838f071c5ac8a83049a2b841048a07042e2ab450f8ac10a1f1294114916084132b040e38b59150600a42878a1f061a0c4440c868d0d263b6c33085f5155a42548448b10838f2a0c0e38205049a2b8450f821d140e00a4104803d069a276a287c24d15c20c3418581470602143c2958b588a1f0c2c1268ae1061a051c18085c9143e147c54184a50a1e281c10b8aad158208a48b1450f95061294185830d049a2b840a383010a3e172428787310d2a20622fac2291769147e186831109e213bc55690951621107645c839b11690936521824d1505103e0528170849b0c34187904304d22b32104ca1f04322ab42078ac0838f071c5ac8209049a0874503424d838e2d641048219155a09342f88a83005a0c341858301028e260c28f420995060824566826915c109363778b5c849705a42fa4209861a0c3c8218a42838f0c3418786ef16ba071c8408acc838f071c54141d7882a41ba0e3c1c7010a0cdc0b5841d155a00b4251830d061609a457081650602172452d81d2838f107455684f109460cc450f8a07005601b40eb81471532071c32d41d7883a2ab45038a8304d22b84036802b09e2128c1988a1f0df2071e76d8209176a071c126824b0d12075c32446f9861a0c2c39486f394fa1724180441d883a2b841348a82883b0c44186909514861bbc5ae8621032a288c20e8b5120de0f4459e46ef95060c34187826d1486410c56646e788b23fca224c4331c0a04b42248fd28db719045ab46d9825a0b02367c8611f7a22522bbc1b90aed1ae608c85951de60a6c0ef82bc8d5f1a5c07f46ab94be22521b6c03106d91a661ec8c9487c3119c1f086f30e19194e32183288c1b) (ReplayFast.packedGroup 6 0xc7c15e403f8a9e0a3c0f68311044a088c105822f007e067c15e82f905f60c840a2862b20da0ed20d6c041024f00bc03240d792260e8c49140d39d7a3a648338db280f320dc20087e0804301c401080d7057100861a9854b069a0d440268063004201e4443886910f21f8419f80a70d52220444888950a5e0e8c0d9863507321b8437284210cd60ee406940798042018c06b807100f2000c00c8011053a0ca41a9854b06a20104141830b0d52049c17e81b9035a20b44d789a912ae47944d841ad867e02f4795412780e20a0c1a886a906a6152c03181ad0042035c14e804d024e0c944de895b0216189c41d43258d5206b41938325129225744d7810b067e047c4ce904f0cda1b7c40d432791960cfc19343258c6a3fea11ccd3f0aaa38aa093c24706a6152c038828300ce0d443548063035a008406b807900060a741a6808f00820134093856d064a08e419f89af135244b4906916a84731aa48958238864b0c2c192832105f615e42458f3914d90c9600c8221064a401c10a432582760b4c7ac85bf0af108e600c80bd061612042418f3906660c9418f8221047208542dd857a86671a5c2054239865a08840c391bc824f0a0c1a886a906a60d34047854b024e44ac6ca85551d35049e14183510d52008406b83530a9644ac03883510d5201e414e83530a960ccc093833f135e08e44ab4333937a234c4ad8f5104da09ac4df82fb1ab5049e0318071053a0d4c2a5804d024e20544ae915712a9049e1a883530a96018c0d6807100f20a74026810b024e19b436f823912922674827881a847301c414e835106a6152c03181ad069a023c31a82390e810c9e45888d90fe223141d18132854f1fc411f88aa850701c406b82b6821f0014635402187c6018c06b807100f20a741a9834d011e152c1a8804d0042225443c88710b0e1aa4087888911223f2431a86fd0dee1adc39b82830b46169c11cc26d000900861f1810d035a0c544c0895d0d52162c4448020835b06b40d781ab106e1aa441140d780e201e4001829d06a6152c1a8804d016a035c03182b3247a260443c8315035a06ac41140d786a201c403c8003016a0a741a9854b009a217c48c8099062a24a205ac22b01ea3bba04cc1ad035e212c486407983e22042038c353069a152c1a880790132018c038887913020abc201832680e302641a981fb03be01e44378071016a035c089809906a607ec8488063067e01e41a6823907260064111822f041e0dcc51484410872070a11cc07101320d4c0fd81df08fa152c1a8837d014a0a9c10b912b08de11b40c58615047101c61a6838d044e0d4c04780a5054e085c03885551ca6396c72c8dc11db24052038cd511a2a352477d869b00e10a9e03c8353069a023c2a58221041647cc6a285551c99035e020809900c20ca400f820d013a088a04cc351016a0cfc04c851f10f63bcc07a88110652035c7624097812e007a06bc0410416088c01782a6813302d403c8353069a0d44020800310260044032854b013224a42018334816b01e41948353069a0d4402080b50c46486c2a080671022000c00880190a1d02d603c832906a60d341a880410666000c0fd8011003202d42cd8449061e3f3c3888111099609440788347206e035c03a459b8666000c008835303f60f1a05ac33300060064008835303f601e4194854b069a0d4402080b5068e132c287cfcf0893152c89f8098816b40dc34e80b514690cce03c83530a960d341a8833308920c9c8a2892888930ccc22445098be60e4a224c3530a9644fa199c3530a9611240ef847d0666100c1fa888686670ccc367447d80f20d4c1a6835110de0c9a224c06300f20d4c2a5834d06a2260443c923d07fa0abc193440b98ce15546664329839a007400140998a96450c193408f8e7a1cfc6b884991add01e603c83510d520d341a9860d011e026439f83290aaa35f2160c2f9175d02662a58e871caa359c744873d0b4220f444a89bd138613740d5872719921a54161826f1e4a30fc735816511b1023e1a983510d52152c895808f06a60d441a680790a960c9c74b8e991ad602642cd8e9b04ca09bc6668e2b1cde0bbc87b4099893220f426a80cb03a631041329225014a3b240748e2a811f0d4c1a882c121ae1cfc20584490aaa0d441a9873f20ba01841a680411816319c04c801f0d16023a224c73f0dae1a54515873f1b2220cc6c9440b86a60d4435483298a9644aa193ce571a9e1cfc2aa42c180f2010416080030647004403242c19022089c43d807906a21aa418983530a960104160859500ca00bc19142c18082133c79c887b00f20c2c16083291e46062414b8065002200bc111803f05922a72160c811044e21ec03c83510d520c4c1a9854b078e00bc1608119064722248a686ee858301e41e3802f044600c4008863f10f60a5c160832304490b0619382470082133c79c881100f20d44354830b06a6152c101822f0592067c09582c121ea452c89a8cb685830b643f088751122225c16086bf05f21c4c224884c878f0104032407986a21aa4185805f00c606f488186130c2a185c31f83c7039a204443d80b31e823e74590917100f10f1e02f83530a96000c00c801d1f9e0d9e031804d066a24a4491892b11ee06bc2c4810b055215c48b5433387ee26ba198c2a11265081e65f8cb907b6331205bc311016e)) (q (ReplayFast.packedGroup 6 0x1348fb4329884e45b20bfc58905522cc20bdc32902f605fa0c2c45303090cce08591d886530ec41f243279f221fd2192c2f105b90c8e17482ad076d061629781848633369c38643079d8e333c1e58cca860b349c6798de485fb089411182ef04290bce845831a85bb04dc16742859cae09947154283804a129485a427d8a163bd427941eb87e207aa093c12d05ca16c4093424d8142087a120c63105da06a409340fb85e203ea104c24d041108e608583070d063f020f6c623046d06fe17d85fe836f2fdc62841ad984a305c1368bfe826318fc17991b91eb1049e2ba9026823f33cc6bf410f9d663a541ea8eba81f73b3c7c540d984ea34fa068d0f51d8a03c408140c58aca0f0204dc09b04ea082204dcc6f04d6316204cca770751025684a839080d306a42138f7e807f06bc01f400389ea13dc315400180060d44020804d01d601a402f8c9b22b603443cc885f12520264000830b037a037454d80b1013602d448c8347062a0a7404a409b81a201a400083510d5203641b3400181a2243415e80d100060134494835100d2217c04c82b1062a246406c892b0002141c4098367153e06fc210846e80d303ac0018001069a0d441a983c70062149442f89291006026c51a86a9124610143808069093e06b40658cf31881026e81b89130136248c062818703263fac771409b880a0e8c3808e8700d2127404d40c58a0e1aa44868637018a228407d818b047608d430a8203041611b4480870b08420a14295892a81f71aa4486846f1dc6108430a863d046e24ac101820b05d60a1448040c5905606ec062816c81df1e3c3ad823f0f1101ce03991a081d7010401780a100c90396176864e81b314ac00040d390fe0cb2062c2190c2a08da04ac48d09960a649188fce80430d0c002c5950e8d000e000835106a601040e69091099e000c408887b1e723dd404a827d000a149c28c8a6714f6163c0108f890a8218ac2f380c480430084777400586a6204404a827d0082000c032802f06a21aa417e8004812b0254068c525000100fe2ba8401007d025604a80031eea00041a8851f018a12cc84240c590be44bc494409799ea319c1368c9e812b00044088f6b043202ec2a08fc30af6204400083a106f60104001806506a20d347ba802f02e6025c3548004810709cc1378e8080e314a428d849480d3445c6be403f885e0dc2010cf930d7100160018f7510220d44010800505b2087c10591f2804344ac0018f751022089c1a8835306262fd46788be118cd00168958929000a33740658bf4800b48643f087f1106e208c1588604800701042678f3921220734000835100be018c408887b016600fc0508c9b01ba06fc001801f0d82083429b85410106147c002852b0042248c42f8a571141000e03188110142456c7a081cd099e21ec000835100e2147c1d0800301b2163c2af82bd052d000e031835100e2147c1ca887b0002204404a8f9d0432017c05980a10082073484884cf1e7200fc05f834d06a6000c07580fd03d5000e031887b00e20004408809500be02cc7e180a122b6326c7a08041039a42442678f39007e03f40018063039a03dc12a8515092a149c03440718002018c40880951f3a086402f80b31f8600640508f410082073484884cf1e7221ec01f834d06a20db403883a110e6149404bd1f3040d01c60e6800100c6204443d800306a23e242ca8070812b018c40881cd0002000c1a886230a823e24038c529077900fe80081b7033e037404a88f080431054225400389ea13ec7ce400180820ca4010800100be025c001800100c601c401f84cf1e5e07b406280f70142326a062c03f00e2133c0208f39004200040598063062203bc0de82bc80f308c4111403f80420004059806300e20d4402090370476486c05a82b8800b007c26980fa800700840008fb301f9000603c835306a20d340388021000a0004020803100ca07c400180e9007e0394062882b056e184c91340c581fa000203dd1ff00f622dc175896c80f70b7445f407986a60d441a68071004200140008041006201940f8800301d200fc0739037053a152c026807901a201ec33886c722660314010807103e2000c07480e705b21cec11280a506a6152c8f940c5853a0c64827407b80f60e8c448811f021a042c4d480b512b501ee440811f021a042c4c480b512a901e641188370fc201ec1db86c70ce201e4092407b85b2089439d80a5103a0b743f8403fa06e089c14e808f0a961aa4159904f1fbe00fc40a887d103a092411c403f8626090435387310d5201142a5803f12b625a4448810b030646ec4df82fd11a500fe1d18965110225540c184050a1a034a000c00506a6152c038800103e2200c06280d1008200841a6803f024e0e3201fc3530a9607c44018045069a01041af803f12260e8c491807b024e088a03dc20d0a060dcc0328439005e0e4a01fc33f0a8202ec7d289191f86247c48081310b6600fc38283b1082500fe48083050d0a043442f400180420d4c1a6808f021e089c2aa8cd10aaa334c03d81d3000231cc25e860115490016038803f03e200120d6cce11992026e01681d30d1e192c26b84bd18e90016010822706a60d3404780050aaa36ac74484bd013500161a9834d011e00146c0403f80820c8c0d6802100e20ca41a9834d0082000c0ea84cf0e2a0194007803f044a) (ReplayFast.packedGroup 6 0x4ac16c80a9047e061206ac12b05b202a43bc860102860bbc3c3877b049a08fc7cc408b8382030c00d812b05b2051404587590ebe05ec0c2875c811705140e080c302560b6405480a7054a06cc140852523f2021406a86650b6e022c096814881170c4c045428183820a0487e812a85030a940d980a9014e051415f81c1018604ac16c8523058e0a043bd91f9010a0e5a163c0a902560b6431c850f0cd10a9600d80c3028a07043c082c70a5d022e0e881cd0ef612cc3c387850eca060c045877704561df20a2c1c10186124c0e8801d090e004c0a284b3054905160a280c28453030c0f7cfbd0eb505ee259817a838304cc06140ef82560b6405487b70f7e18cc077831a8267149409941459f7a19aa061c01b0256030c3c1814505f20b420a2c12b028a0be43dc41458f92134c3e7812b05b210bc7cc40c380361f2409582d9028a030c3e7847d0f7206162188f98818704ac16c84331f321ee417780c2828b04ac16882fb05de1f3c061d1550f59006e00d80a9044e005c05e864f018648843e081ef0f9e0514168832f059e1e6415987ad0f9a060c3d341458f9e1d843c181a5015211541848493003a006c24882290616070432282cf0f5a16c4096866d028a171c0cf862b020a160c0c2862f0f9919b60e0830b0f9e11542498487002610e42bf86af206114be09681a50152029c09582d9072f035433285b702910b3e177812a84531f3c054812b05b21ee4077822883df030c3e0864f02560bec16887b9015204ac16c876f05560dc4077c6c90dc6206a061c64f03de3ef405482270256030c17d80ee818704ac29182f701521d6c05383090eea1e443c681a508a614bc09680c308860e3c3b3835f059e0e5a061c75b0eea069405480a70612021406182cf0ecd0b1e04282c68cd702a411380ee8c9f04ac17f81ef83de074400e801301fe2a8a024c0491589189e800816e8ab3031c012855910310c5e15583f7021a45e418b44dd807241c226dc4dd08ee136a224c2eb22ba3f5c22446058b961432301cddd04da384a300c12b0a320bfc3bc45dd867e152216ec2dd0719106e20d8548885b06a421643e387b20f8a2edc2f71ea9026e16c809a80ef01dc907432b89260caa228c1b508a1098622a826080b304f402c44ff8c7213fa022c045147517160228aea8b7701144ea45b3808a2cca2d5c045165d169e0228aca8b47011453c459b808a28122a1c045166914b60228b0a8a4f01145934515808a2ce2233c0451655111e11380a91f0d11061708542885b18c48074425885a466a1dbc1af0ea105360d1814c87530bb48df439b83463c921ccc4a51db10cae2c7875685b70b6c1cd43258a42111a16fcf6b22a50b761c9844106e50b460548761047e1ee2167c1d1039a042c086878b04561e4a14ac63d1fcd0a063d4812d0ef504ae233812a849b0a04219824c85031dfc2128780849b10b43e242298c660c6c7af8758825704ac14a801d002608a428a878705ce03e416e42298502029414e82e905a20b3c0e78221015207440e6824d1d9a09b468b82291a0109368ae86c50e6a18cc283824d0ba90b7605481cd039e321c63e822918e10b4617480a90926121c0e681cf0af20b743c2424d83a2073c2d585b105a214943d6412b849a04ac3de80a90926121c0e681cf0f7615e416ec5711bf236a41148dc4859f02a40e881cd039e36f46eb82291b410936095824d02561ef416e82ed0ef50a4e35987b7035e1daa126c515189108f60158a988257093409582df052608f43d34239814a42b2095c32b047a1d8405480a703a2073c11e876f0f9a06ac0c187ad02860c9416787c70f0604ac227842d05da08e2195c23d0f9d0a5624981d1090e470a149c1d1039a0acc14a82930c260624195436d83721a1a16fc799047b073c1b6417ba2aa1d8a099c0a523f102a6293817b015216a411e83a30b361d82054c527015207340e785a91dca1d82054c0a902f6149c0e881cd039e3fc411a86150c3a064c0c582d702661e343c7832d166e0bec3ba91550f4504ce2938ff10c4641040e781cd1dca1e9c293817b01523fc4311904105be0adc0e681f9009a1dac09987ba85bf3fc40e781cd046a062c30a832d0c2a124c0e8801d090e004c59b82fb054b03e42bc8aa2815305ec29385a3039e08f42cd80a905b20b7c1d487ce815302a47f886230a5a41043d38399054a1dba1ccc3b70d921b8c1cc45a38a4e07440e681cf1fe23b9411a861d23da1eb211ec23d039a073c77287c082f705ec29387c90b3707340e78ee48b170ffc8c2456587463e622aac3a5092600741e2877b0f6629443da423d8176150411e417b8a4e3fc40e681cf046a062c30a84730a4e3fc40e681cf1dca08d40c58623208207440c9861d05ae185477183f11f5a10e420387c30f5a1e9c3e387cf0b1605ea293c7891f7a1e9228fce831aba09b4712451983a2073c17b8f7a8a2b029414042dd83a2073c17a82dc8a1f02148fc44d385fe119a259c2fb039e1bea23ec2fb08cf073c1d4c52b044109360e7824c8287050c1d444498bba180c2ed441f880a467a1dfc41f13ae0efa209c47b1ded102e6478699192107ae67381eb19e90f967668df887c70f6c1e78e9087830f641eb83cb1d250ee62158435086226da1d4c1d1039e171416b437194ca0c5a1b6c52504410d9e3188466866b))))) (q (q (q (ReplayFast.packedGroup 6 0xdca09fc13f003d0fe613a8c94879306142fb830d06010ee601185d28763444478d831c874f082462e4397880214f2023cf6d09f60e32021c047008605e218dc0f50ad229620c7c027031d0c5e25e901282270fbc08980fe85e30bc418b8ced07ba332a18bc3d107a63352178c6b119f104de0dc813705e205b2058c5950232257c05a801f016204fc0bc404998ce2e0c08e8c5a800f001c0244315800e2f8a05bc007016d01ce00380728007001c0014303800e1aba168c0070ac10b3e0038a6c858f001c5a44293800e159a0e6c007209107160038f16833f001c2a84197800e1a5a0c2c0070c5505e6003819e82ef04b42d883a682ab055420087d082ab216c1f9885c8293001c0aa85508287130c2744101890a13a204fc5130a99005e17c82bc800f3d8400b8007013e05dc080910103090406003809f02ee44040808017079e2972080c0070286027c0bb8acf150e291c0b480e9020200e40cb4017800e027c0bb85f31442050c00b40078286027c0bb81790292071400389e901d203f40b389fa82f305e40a1809f02ee07344e6855f139203a483c89c7201a001a0e6c149039a050c04f8177000e07147b08acf23a2282a0e6c149052605243a98553093e073426c8727054b1a547f141cd88aa11644424149829205e425781430cce3d8456741798286027c0bb82a5039a2a545698a5d01d23d845b09079143227a44f582c70202051c1e68b0907022dd459d84a5019205e2163c039079a2c220e6c45508b20734163840915c50b1e1e782a4839b0a9413a81cd04ea28740a18a69056b03a487742a59eba2a045a7827515bd050e0a182691ec205245434293813e05dc0e280070d1627d2140c7df0fba0fe43f14143848e027c0bb828105263d340a14293813e44040bb428188aa11647b0888915c5093607489e8845300c42f74017838a005c51641cd87aa29ca0e0c4c3068d065e6798af4831f03241dd418588ae11640a183c91481052622a8459111105162708494813f027c0a283cb029206141aa80fd148d061604f80fd038905260a283d107963d8457a4145828a437c04f80fd1481051630b861f084243cc04f845508ae0ee40a284230852235a0a2c45708aa0ee4468842f1199027e04f8421031e065c052816e813f061417f90e1028a10a404f845508b205240e084091681070622c8455033b26b41fa89c0828b027c0c282ff08ae11544db857508aa116422b8ecb0af610245b0409f830a115c2178423028a027c17f82f912f5051622c845705fe269a04fc18505fe0fcc211842f030a0b6422b809f1fd20aac447409f833a027c0a241858842063c0cb840e8293115422c8457135a0ec44db41458846115c22d8145074610320a2c42f1069050e5948a5c820b0ffc7bb41038aea10d42eb40d58c76402a049d21518d9022e04583ff08022182045c85d0806249200dc23f11d1005e25790ea8027050c06a801b011614d4049812b002e004c2a68065020a0614081875b019208740a24105802e004c06a8065012604ac0e8801d0cd60be408280f91546033c3ad414381aa022c04981d1039a184c321866b11b6050a082c0930256074400e801302a60be407c40d5820a006c04580d503820ada06ac0d5011504160a4801b011604ac16c81d1039a08ac11484e71e26152c0fe862d0c2618ec3208507009a489c1498889020a09343dd8fd10ee1093612687b3062a1daa126c12b05b23f4418187728453022c00d81c18c863c4a0a4c08b053a0352099c5b9227503be7f1868d1da629ac13d82b681171d843e68149012607440e6808b01de04cc11582b682670524049812b03a200740e780130ede0704081813318ae03e40b28145019206120e0c76f0126052404580ef053a04ac16c804d0f721f0c31b81c083df100c09241c187fa4662077c0ef055a0abc3b5408b811605260a4812b05a21e9c3cc87cd05660bec17c876f065e1f3c3c180e50f91052609581490f9a0bec17787cf03061eb2045c12b05f2024c045418583a205ee6ed8e0904da34b20a4c27b01260b4443782b701dd05160e881ac82870ad414f80ee8117007400980f9011504ce09980ff192904ce028826d095236dc64180f902ca051c60b898303a5040e0e8814281df0744061cdf11a4e09b46ea40938926121c2be401b8036030c0778093020604cc1d18fbd0f29050e5ce8745175904ce061801b01de024c7de879082073f643208493003a121c00980f902661ccc239846d0ef6061c203857d0aaa0f1481881030f7904ce7ec801d002603e42498017090e1234221857f068e101c354876b225e1eea049c7c10f720e8c3e48733088a110c21c87830f9e1f1c3e681a5012503be061801b015206c411f80ef0f820e8c3e481330f0604ac16c8143088610e43e787c70c6615d421241438026007409981010f0604ac16c8493090e1dbc18b87c3080e0eac3e7857f206104ce09582d903761114237876f080e0c5c3e140ef8266030c29280a9047e007400981010926074462b8c830a9609b48068c9481ab139c86b40c383de1d82045c1d100d33254641826d18ad006e09580a90036030c0e0808b045201a43d582ef0a321edc3e5823f01dd01a609581b301aa051403484b305de1ec4219812b05b21ebc3b482af083d01a609582d90f52050c28c87b50f7a04bc3188068828b) (q (ReplayFast.packedGroup 6 0x11d615782ab12fd0ab6156889288270ce4209848680cb01942a5440f8e4a1f4a032c34b00c9027e207890880cb0194801809f00ca0cbc23a818908ae0a7c4088298813f138c03286410db6115c04f8ee91fb21964009853309660dfc2eb80351d92174400a81c08967019436d9003102212cc32c80130a6619ac2ae86f0896737ac5e48da5007a12ca39dc213092912ce72b8e6709663982392c857047e2142032c08b0e2a02cc321845720ae204405991b100c91c561a5853c8e17243c11f88ec8e0b028c01d441f894a107c0e946ef9f52074a373c6411f191b863778e1a8107020c37046cf9ca21b3c3738df887f72dec1fd8de68de31bc465547018fa6201415887fc87e70fcc44546fba38207a2378c3db196d019603288610546214a032c2af00c91bbe731826d1a951bae1338d248107020c6ad82711b291b9e1398d288dc3353c72782751cd103b6076825e8d9f39446f146bb8faa317a35bd2091ad51a9e613826d188d196e750826d1c5d1646201885a8a833a34260c26d1c51123674e826d1c5910561ed83cf1cd9058e2a0921a82b7058c0ad8178873f319c67a8275197d094632d87e0837b188c2c840eb99ca32f413a8c62803f03ac00f4155907e26fc1d1899e81e333cc2a340ed81da03c2080c85d1086037642a915510c502fe11186cf0449019615088f8803f0d34000801e80b71aec6be401f8aa60d3400f40338a56088c11282f72129007e1a8801e805732246798f56803f0004020802b0066007c1cf80dd00ca00c419f805a803f0d4c0158101003e00cc7a084c100be02fc35486a6820300ac35486b6815f0404806402b800202bc0158f9f067e0552015c001015e007c01980b31bd6379460c802b037a37bc79d86d70cc6379460c802b017e426c6dc8415079a37a20dec37b07ae37b2057c01f008200040328031015d02c63708c84815f02cc642405f85de425200fc00106a6007a02dc6a90d61007e1a882b9057a007c354834d067e19b200fc6a90ca2035c7a081bd01ba02bc02f805b22b602fc019834d102202c4529848d20c6007c12890950d4d095612a829a8dcb34146798daa8dc73a346798d848d33141c34c46e198ae09cc64a46df99e63222019c351006517e60748d38878f09ac13a8d3c816717e415582af121d00ce000834d078e00cc83086a9057a184c8ad80b305320a7c18240b380660f1c51280b310211b3e10583008d7f3afc1368e3e878f00041e346bb99e63a1a1e3c34d011619ea058c0b103a208aa019c0010d7600cc1e346bb871a010403280310fde41dc1c5415582aa19ea35bc65101ad1ac64448c8e8aa737ec6798d2c891300b43584483861e154a023c4890906011a359c02b17d11ac60148bf0882b0e3420a83928baf175c1c9410189160402357c3d11d691aae2b580708d4f022c34f469b918a1fc41d188d28d332284495892305ca240206bc0d7100519962808664802300447b2469790221a2626782de8d0f33041348ca2874f026c1d3454589323bea081c2ed02050aa631782a883df0abc0f744738a8a11ca2decff1207101ae241806a8a7f16a429f41058c6a041202cc5bd00b116a62d4801280bb018402e80630026007a179c1a505e50eee01383ba85530aa48ee446385c6118a20dc59512bd066e0cd841a8d0b09d465b41db817a05e209dc13b03b519ae3358caa86cb196400983648d07085c1c6466d911219ea335c3cd1961011e24780468bcb1794657466984ea09ac6a04297852e46b447842459ab630e41228e7e8ccb46b47e741db8256076c16a40f181e205e232cc65123ed19565bf8ff71df919461a98fc68a0b23d44938925030623fa1ded00502a10b6e55d8cbe83b7084c0ed82d281c30b6c0704117822e0fba1b2c5330a0901f603e8214803b00741de43198c620c641b2453d9cae33cc6a7442d8a7a0612172c2e50859193e8b782588c9318ec2fe464589c61252094c1af025118ae31a85732356041230fc2cf201902c618780b08c2f204411545d58c6617547eb90548c0b3dc40f54373886210bc45241419a5638041368dd880ff01fc0a083728c0300f479945f990ae0ab443045ed90c60abc49645e598c609cc67245118332144411d45d788723ee22e9c5010535170e0dc8fe48663170c15783308b87170c43545058a0a12522e8c3bd1701173e1638f208b8f18d431789be8af3129c25586bb1b3d146616b85bf0a3115461678578838b07142a845918c3616422e1c2a310c9164628285008b071fe415087d28acf19247774561a11e07f22aac2b304010976850825c8aa714040c244f789ee15462df84948a7b1b9c2c884948a5f06bc3ed45198b861252289c0c700ad0ed61da91cc882b105487c450f91ba10bc46a45018b26163c24a4281905e0a0226cc0c717d1134e2f285ed030912ce0678f3289230fb41ae4317862e30da23bc12b0c76259c2fc43178196031c5e54099894602642794257862e13ca02ac0cf00a9076e12b849480ab00f401380550ca2196476986d703b611dc2794487893a195206ec1bd01b911f6143908e88e74724574445b81d2007a206c4b72109066e1da840c831b06340cd80dc88b302741c780810445115e30986230a99115652f917f0d5510962e885cf1d61108e06588190dd60eb220fcf030c09027e298809e881f08fc473440d8a02) (ReplayFast.packedGroup 6 0x13ec2568501041a40dc18884e100423c740e08015022a0a6c7c980ef07c61522077c0ef0c0901fe119852b0c8e000c10f84fb025607cc256829d056e1384038807f02520e2c84a839d04a904a627082b70c8e04ac256847304aa081a03fc4ad004204ac280864709a20dec03f850b0252019c3364129861e0a4c81f869c80ff04a403f8672846714ac10f820b040f038410341e58bbe179c2e7419b9d3609d46b5415f97ca0f545ef412992fa260491e812910f101fe70482751a5901f603381e5021e071c1e0400380fa000c7ea8f4304320bec03f80fd137215ec0acccd5026f33cc637411ba1460c54119864e816f33cc26c407f83fa1aa420386890ac1001e29f825702361fcc420881f245e205a001c00300fa001c17d82f905de0d741f88698800701f4003876705f20c7c1908219043a0c2c15981fd06ba158402584cf05be3dac24883eb07d203f4001803b0a5205641c5807f016e066a079c7f31082455440f4007a3ee001c03e80a5026e0a74079835d07e20294042852b062e057c430892d11460e6c492415f814a14ac283815f124615c41ae83f10366160430483730631057e29580a5010a218c49388a506e60eda09bc35d056603f41b6400782be001c079c35d01af102419f80d6800f0d74003812b00fa0acc1d48b3712b206e409b86130c2241dc079840904b20d0c1f486aa875301f4159835d000e0db6295812b0af610241f482f102b310241a1807107d214ac1bd844b0b82056218bc3a90fa5095e201853e846b111c11a423184621b020afc0070a5615ec07541598af60ed438c844a800f01f4003821f071602040af81590bb9057e204835c82b30db407e40078a5604ac03e830b06ba0fc407e8b37037205641d986130c22001c2bd840907d20fb41a1833f02be01c405e856b1fbe410c159828701ae1b9423182571a5a1bc413a8e0884af0c5c12b8ba504ea2f7212bc0c7189630fc626849b04ad118e3fd880708c62002313c92d124a10cc451450f8a1e10c421a89c08ac30acc2b0453f8fae1f8c3ec81830fc907964c083f5247904fe78e823a80fb14ac2bd807c8173086410e82b7027e07940dd862680fb14fc03e852b0ece02e415e835d080e086410e81fd1f12423c23e84cf00960a3c03886f7007604fc0dd84450c4d1bde51c80fd21ba3d2c2b5453f8a5201f410c80b91ed60d742038f8903fa14fa03ec07d057919d60dd8445187501f603e81fc819b21e44c0923d0b0e04341f386fd0dee19d439b81ef02462a3c88c80cd104d154607e84cd23b62602266c4cd024101f63a8876b014a02e43b581bb0aa201f410f476b9c2e03f41d3407d89f6111403e420781fa081a339cdf31bf20f6c6fb407d82e23d4c03e4551a26e0af21ddc0271705073e00483ba8173073c2a8835d017213ec3394551839e02e411881e684ab13dc24141cf8cf214ac15e86470a5202e427d821b0432073c0fe9091099e11f4847855100e2120c2df8255215919e615e84d3a26e07f212ac3b3074d03be0af8c7a817302e405280ee83b70a1c85140ef83ce02e4295821d01de11f40aec0fd0af60e9a077d13704a902e606d8751043e0d740ae81db017207f40ea8a1f05b2141c89b897d08fa423c551828f10f2019c204803f09a60cfc0aa40b9946a3dac12a80ef046a08dc1f480b9243509567b58f2f1f121ae443d41db82ba087c16c835d07e2141c14e80fd05fe0af40fe913712fa21e40ed8761007e05520edc97d10f23fa401f825482bb0d740ae80690cf20fa47b8415d843e0d7407e83b302ae057415e81fd03aa287c89b876103b6423a3b4ccf302810a3669b8cf31c01076e021828d03b514fe34b853f09160b7a2c7c1df03f909565e088268317163c038416d8326062c0b641ed83da0952165c2cb00d1079e0fe82bc827f14a418082b71c2e07940f3813e859721e44be8401012d04fe03885191f8a04fa0c8c19105960a6a2d7c2370a7e08d4311861d088e03a42d74767a3ee004a20ec3b301fe23c4074829a84ab14fc11a819904aa111a070c41d117203823afc1550ae2413a285c155209e142c2b8873e8eb71d6c679875e8ecb3a341e68ea2885b10b41f747259b0e0f546ca471980b209621e3c3c71c41057e0af815902f103be63b87250e3203bc35d47638d5e0d723b0c33f08110ed620483b508951d7e6aa8e1f04da39ca3aec8f1053503162dc80c4876b14a41f58343076a01c239fcd6319e639ca357c4c31e590f061688f5a821f0f0408743e39de22c121e0c3c107c60f7439f43e387821abc74d410f821e0f8c74e83cd1d6d19a66ca8cf31d35147e334851e8eb709a413a875999e638c23abcbab04d62e7a3a9c6bd164a3b123a8c52b0af51d163a2874798ba33cc65c474584d233cc64c43c7878e487a334c6691b3209a472247418e8203663a2826b01b11d1672082691b291d067408e2304da356a216c61b0c461894216473f87a63a3a39ec605074d142e0aa82ed0d350ce619c850a8e4b33f467583d519a11c8621a889e862f0c5c06580cf16f91bc660d8df501922ec2032c5250a9614940fc806488eb11d42a6466b91ea0a8442e43a9900e20041d487e68baf2fac0648c8a85cb20043f3880705ca1fea032c34f00c912ce390828288eb3ba427e4121a1e204843f5407580ea0e3219ccef506710ab623a82ad10ed))) (q (q (ReplayFast.packedGroup 6 0x1d4c777412180e214ac00e801f007e03f4090407182520cf40b6801d003e14a407f852b12f201c401f808b157e1c04403827f100904a60b6801d003e1d8a07fc381026d020e4908427124901c618581b903c5007607f80fd02da01c4354801c80e3020c07f80fd02da004c0b88385043e146c19e84b502520e7c1d3888906960d341a1856100e208342b185d082e303fc07e801d803a04a207fc083070a066c0b9816d15e20cf400984dd01fe005407481710372062c15b8eef0381062e0c58172838322243a040838106000c05280a303c1020e04180030331020e00185290a56066c1c584f902da004c5788baf1da2191c0418889038234e2041c0030105078e713830302e507061a18f930859066e0e083810006066a0e0c1c100c200740c58128810705b404141c1870e087c00e852b070205b400981c103f201c40f189790331078e0f186472122222469c833f09920a4a0f1cabf104a14f20f0c1290bde34e20e0c4e1099e07f20dbc61520d1066e5d7819981fa04a20b8d00102e1062e2fc80fe82db0d240b6412181660fec0908ca882db14ac001816d0332062c05989b902850666001819186a20d3c100418b975e03f20b6c0030251058e0f981f106b9058608e8b9082bb09ac69241439aa633cc72e4129828604a462e827118dd050e654868518b50456059811510dd04fe42888ed0562238a09bc14306b9045608a901b231a407430d862309f61394241412984de09cc6624115a036077c10681f905320184478411382c22602010c02108fa185a05cc0b912360fdc43040b987ea164201fc2bd003b00748268002803b044c001833d0a560e0400e80130a0e045405c82d9056e077c01f411592b20adc0ef85508227007470b806881f70ff42c3810d13b20f9a03dc0cb1f6d007615e851b0006007400984b503e600e403d401d80060d24001803901fe005407d80fd096a137410c82d90a3614ac1c283770026141c4bc801d007e044c0f8807a822707f48478eef11122afc34f401d874216bc0f18495003a0d1a01fc00710f200fc4be40fb8006137428d8003070a0ddc1c084b500260d2407e803901fe389c1d980fb069a07f207dc4cf092a00747c483a10d3a42b430e813a81e7078411840e1885e0f8200ec58d0225000e001801d01b307dc00f407b856e140420e401d80060d4400e40638a82359a00ec00300b2018c27a86230006007c0f8852900f6131c00e80d280f71d4403180030082058c001801f00ce19ec44486a900f5034e030805d016f083411a406380060164031409b86fe254408b40638a5615ec001801f01360acc3548063016e07ac78a912b012d02de00180fd076627a417c8b3701d23b3c11c409b80c601ee001801f00c207c407082b7002610742c9818a80c7000c00f81f1046e086c10c801300d6082c03085bd00c61aa406982b30c2614a400e813f1112122c25d824504b60362031c003003e07c411d819900c216f400982b7016a04fc2659063083a181202cc063003d00ee4c08571000f2f0441f400380060d3c01d8979000d00ee8fb852b0af6004c2958007000612b4268829d0d5e07cc270803b043608747a1851b070e0274051807108da11bc05b80590c5a18440c3809b05aa01ec339407d819e024201dc0070d52000c003852b0d5e13840f98013095a01f410c851b00e200ec23686130602045415b403b8d5e13840f984ad220200ec05b80e18fde26048978878816f08dc11a82df0c46007204dc87913020efc91e407d8a56087c04d820b00fa19ec33985531e9204840648c2507b6307203ec4cd00f9026e070807d81de1cfa003c007014a000c3578007000614ac051809d0a36087409584ad09c201c41a7812b00b203f42bd873c80b30d8c2e84007a3ee001a02ac0f31071001e00186af00060d3c03e852b0af6000c27082b3002612b428d8071000e19ec444836300aa0bbc17c80fd00761744860806880ab000c295807d0566146c00984ad000e19ec444836309c201c42bd81f3043e19cc02a80fd076603ec82190ad206e05ec3af875b1a6d0156444803b0ba2006410882590135001e009800309c214ac03e82b300e215ec0f9805504320bbc19082f901fa016409b80fd0af6001c28780970a8e054c05b825680b300ec185837b0896016411a806705a207aa02ac57b02522cdc0dc861500aa03ee07d8f1502ba222419f816d0eca44a4827416d882a0f6c1e782751ad105760ae819b1cdd0576679872480ab01540b68f73047642b202ac57b0766410c8568227206e0f1c3ad875f1a2235cc02a8baa8253087c00980710af612b407e803b025213dc108813b170222241cf4129802601c42bd812902ba04de78a810e825303f42bd837b0896016412c83a6800f03f42bd809702a606dc0638006822b13dc0c8825305ad03be2ba8573138501f6001834f00f9033604b854700ff0f6c09b407d857a14ac2bd91f7000614ac0f9807f0432146c0668647095a0adc07782f5056e191c009807d1d8a0a2421688890cf625f44c08879247a13fc0d7902880fb08ac165888902d201f433d40ef802612b42808301032203bc166825315d2120a077c01309c21462066c4ad046e12fc15b802105bd01fe8fb852b0af601fc001852b03e60a7415b821f09f612b40108889019a19ea03fc00303e601fc15b812b043e) (ReplayFast.packedGroup 6 0x51c15583bd06e1069e33f86f482d7129424f8e108043069c42780208007000c50f81d5209a0b2c0b583110616066e0b98a3482d705ac83f8ab482d705ac55990bf144d063610d826682d709945314003838e0b3483f800309a2287c0ea82570006134450f81d506220c2c0ff80651e5228d2001c003059a0634133407583360892001c00302d602140c6801d02d60214186831100e9000e1a38003038f0b4453140038cbe0c3418882190842000c29289ba8007197c10c8421061a0c440e380031375071e185865f031a0c4451a8219040a287c0ea81f906b60f5c0e342198432197c85f823d13f227c41368a14847b086485f823d04962a245b5826d15a1092e186830b049508f610c865f031e4404310830d0c521864312831106160f24544814704aa088c84a8b168433197c1028a1f061a0c447a68343061e2a24517868d0d263b6c330821916ca17d404a8aae84330c3418582190be22abc180814704790c3e102830f06160f4483f907d10de2b5a1a3c20519e62a321a1c6070cbe05aa19cc4c50df50c9e28990e907710b7623c8696809f152c401400b810e013c005423385ba318a0b6c48f02d9064e2518efc8293064c0a441af885e06ba03dc3370465016e03d845d00b50c7624c841281370e9404d43198ac208020b6c49302d9057e361815e8237429408d4317980233cc618421f892a0dbc1b2421b844a086c10f41af835e10041b3414589ca05120d3c1a3034a069c3ed421b80b2086a18ac01f23ed086e10d80da85ff1d7415b417186fe05c216ec025172105660ac8d81093a359a0acc49f09563a22011c1590696008a149c0590039008e011834d1735008e64a8cfd00462fec1c28cff18de3f8c348872d202a0b72011ccfd010a008c67f804d0525008e24c80c70046195466d8ce506ea0d2467c8cf508be108c63742e5893e3b742ad42dd86f2336a16bc26500ad0486013812085ab02740b842d199e60812166c205010a33cc50d42cb84e218a430c854c8537426410a429982e60072073c0a505b900fe073803e8513166426a40579a860a6c01680291c6230bc02b83851c95015e14d8d430532392424f80571b4612f426b87230e5a350c0148c2f005a38c414c8e49202a0a2214dc0571b460a6472484bd2176350a02bc29b1c7a015c6f080cf069a2f0a14dc7591a85015e6a187591a860a64724829b17863f8c349868f0cae192c1a480571c82100c26d429b85960a6c14c8e4900b20d5c0f88e411c3a168441e42cb85360b2c5e1805910050b2e6a18de1053239247f186910d4a204411382428537196414c801d0a9507d60fa801e8533350c1a587588527036c00e428d80121d3a13ec4a304f90a2e251833885130de471a41218932048423d833884ff321c1fc8c5684e3196400e41178afa05d42ae811684d7211c02e4267803a089212ec50d1925096625286ee84af07ec00f42558052421c810424588760c7211dc63b1e1908d67da8234847310140d78327024508d600f80da84671224359423183e2007a115c18505160c52114c2f9044908761c283830bfd084e240848504b9084637683ac840f0fa420441e38fde0e0c20541c1879e2f52041c083114506e629580330721024e0498cfe831f15e479b41578eae09a413a8bc282871a1c63541299d8609b4723411597522f9a087cd971d8209b4721405b88a2016a03dc45100f606ac41040f984260882077c96712d501ee228805b10ed01c6838810e80db077c81b405b836614ba01fc15701f10076295801c80432994424401d8af601c4010904b003a00fc38e8021043a08642a9828d060a02c4139826717fe344c6958d2500da20c40c7814704522e7201fc1290042149400e821d0432141c01f805b022a0be4177832f01de19a47df869b209e05542e382af112221d43f0846108be01ea077c75f04e60cfc4448c0b1ad63474253888280b7008429280ef028500fe09480210a4a007410e805b03721b8c08a82f905de0cbc01f85e48373050c1ed8e54822b004c08a8112825300840c8807080ab33cc655403f84e600fc13382291a7900fe139803f2226015201fc2af04e615c488987e4804315ec292800300e241340948525007e1aa400e82f9000601c407e8321063e0acc177830b043207c40f9811b0ac23dac01041298a4a0d2400140218702008207fc2f901f901c600f807081af0dcc390892680e3007403882f505fe0be40e0821d0a0e02cc1fd812880e314ac0e0801d043a01c405983fb0fce201c3e988050bb21ff2038c1c1065e01c42bd80d680e314a400e8525043a03fc07e807081af0d2400e821d0382141c177832f07e20b941fd852501ae06e42a98273222504a640387fb0fa620143fe85710b6204a2010c0211545070600e80170a4a00740e0857b033600742928381007e1ccc07e801f043a0d24038c08b157e01c20e0c2fb0be200fa0dccbdd189a031c704419b8a4a000a00ec52b003904ee00c813b042900762bd8525003906660638bf2832b2044032418b84ca39320a4c195029101ae2d4806a82e701648fb417183a2116a0b6c4850ba105260c38148826f0ffc315412985d21752090c027090d008634d903102a9007600e801f02da14a40108385026d01c63f3880114ae1f4a010c01d0a5201c4090816d0d52066428d82b901fa0e7c44483a70042)) (q (ReplayFast.packedGroup 6 0x15dc15e41238e1e1c3433885b7024605f40a541c788622f32008c0111249069e0d38fd90021069e492905110c106560ca82e9125906560ca904705ce228a0cac63b124a19644028f990746061448a414f825e18e432c880505d60bca0a6c9250cb220140a6892d05d63e647b783a31f7e24520a6c659100a148421f85b90c9208ac16c85651229004645186590f3e19040a68421086a10ac7ed846d0e6624b449081870a420b44099851707860af42ae8407064e0f143738011032905364518861029a04bc49084390e66243c0e884390cb2148414a82d107260b6404281c6829b228c43086410cb220140d28343124210e47ed846d0e66061c1f8890f029a24b4290829505a204cc28b839305b215b41d78085029e069c1ef43439146196440281a5068624b429082d108860c941c4808506be052c33b86ff08223eac48143438b92074219ec9290a6e176c0e8417198f60cac0b8414d9ebe0bac802814c866b12a42528eb0866709cc63641c197ae07045ec423789de1d52061c0c3046e1bac69b432b853200d401c822522020e4a193c4df0c890c5e11b86e08623122462f430f8c2a48ea185c10b0b1209248ce833285270a4c185430d8cbe0892185c2250cbe04ea182c55f002a15fa0bdcc8b1a5a0a94704817b007237ec1ee8e07220209d46fa4303896e28fa0bdd07119160c0c7048e03060a0c0c15a817a860b0f546fd4303854a322a17fc60d0af505860b08cae85cb03f402742dd9a6a09b46ef42d78af606f2076cd4f01da395c38a874b1cc903b6076834d179103b607687151cc903b614c8e6709a201341ae8d4f046a3f8c61a86910e5a405407642cd80963ec2128c25111210b2e273801d01b50a9609a80fc852f00b41dd429185962602140c275004508de13982d6843f172c73c41fb989a00a475784690d1e192c1728eb08097012c2738ee70c8602cc38a40ed86f2397a025c4e7003e3b9c32186410c261964032887b009607ec106820b045e087c05280a303860a5c19580ec843f139c00f806503f63b9c320887b0c86196410f828101660fea10fc20b0acd07ee2738ee7003e019426286590c2209c400982dd0df2138c2b4821f0d79015635082a4809f015465581fb009e32120fdc055069632aa02ac33700aa316a037c5eb0599013e027834d1711013e0378caf019e013419a8201009d01be65a8caf019e0e141bb8bed195a01bc1dc83270cba192c37484db075a10141a48cb283cf033c78741d18af626e407e8022837b15d40114199a20211c20aec27502b906161388ee882d32e0c1338b8882233ef40884135a08e15ea088c29d0b8602ca068ceab0b9a3ab2060c5e10bd2061200dc01b100101e603c8066812b089411182f502d20252054c025171901ce7cb844a8057175c06781988033385c0f3401582e617c4340850900070bdc823855f04be0bec10b825b022200548af81d1000612dc1bc82d1037a0a6c29c80a9038601ca001c55f04be0bec10b80190be6034412d8ec521ee17ac2f1838908ea030414d8003052208dc09a8a35005503062af825f042e0bec2f9838901a2006412d8111002a3b1487b862309fa3dac0608067005504d680681fa8153089c054853a801f003c09a40c1857a42e43814045808a0302152c0450c1d0a6e2f585e30309086e117829a80d301a414380b083bb007c03241cf895e0b3424a4045808a33cc2d1416f887a04e40dd816e808b01142e2834d06960d242dd85b308ce07742d585a301fa051c0e782a50e0d07761c083750a8614b44b986dd0d2a3f8c2d141cf839e113c2268437079617242068526839f077428a859b039e086c29388b30089086e1ea83830b89073e2d581cf0a8614542e584a103ba166c1ee85c506f2125c29641dd8a2a07742d583d908ce0f741a485c483bb14540e7854305fe149c2d1821b03ba14b210dc4530435077613681dc85ff0f542e283cf0692119a10dc4a11491073e0e7821a83bb07742d341cf8a2a0e1c1c285c507ba16aa00dc01b1215036e06d83fb039e0d2c18241cf86960c5c17f834f0a7a073c6798e5b1caa12942118f0f080a20f20e7cd471aa2128c0e78f3285ff2f140f2ccf3174102be2958359015e036c00981f30962199c19e822505f605d42f9845905fd02be0f280af0be608920f2c52103c902be1c780af060614dc0194303815e18ec16742d1888618f41a4846c845714d41b4902c8007000c11541e580060792167c0030c3d03b600180ec82b7000c0ad40438006010a039c00300e50b3600182ce858f000c16341cd800607320cfc003033d065e0018196830b000c0c24179800605e202cc0591ecd0b2e2b98022851b099464c426784e6008a0b0c16119b9098e00190a7017a0c0a0e2c61b038902de00780b684af082c11040b7803202da12ac2b30c19086682a8f8303dd08168478eef1f1104ee09d8cc1040a32e410c8cc304aa32ec2778c5d06b20a0c5c54255840a32e41bc813b1982081465c8bef04aa0d645c5425598ba086466188190432330c62e84a50d26198465e824b81920a3477f413b98ba04ec5c58fe3027608646618b8b18ba1a3c325823da06a11ec141423585ca3fb440c413b840a0d3465c40ad9db63b4c056412b8256125410a85bf0275086e11a801c84331d1c00e8059161d08166798c5c83ff09bc1318c58838f) (ReplayFast.packedGroup 6 0x70201ec00109ba0ad4880803d1af60f4c6bf403d89ba00f41368e36807b0f4c1368e38805f073c39d825e800300bc1a780410002012c0508e8d1fc2018c4dc4001805e0d3c743829902f6018c0008bd30082089c2618f211ace3a3479a802503a60044346859d1da639540448dab007a438c0ec4089805e0d3c743806309863c847468d670022167472a8f2f0981018e048802f0082018c72a81f300d602dc0b98013028a02241958cc881230104113802f00c639540f98dab0532028479a8d6702f60d4c5e98025007a0d1423d90b70d221cb47468e8b09860b7c3a780c7187e085c76b8e6a81130d3c04440418082018e6b38199005d010672a802f008207dc5e98d6702f60a640508f3503e636ac6648091018e04da020ce55053200bc0508f351ace05ec000881117a636ac0208cc9065602440638c3f014a002c1f8829908ae026c05c4041820600be7e3802f187e01047448159001605ec6b3822705862f84348868f06261a94325824320ca135c0638dab09762f4c0ef854f08aa3952017c041044e3a2414c8e8b005e002c6b3806303e236ac25e90350e3e1c9c76986951dbe11a2031c063042e39ac6b3804104163a240bd82991d1612641138bd3004a42dc351868f0c96135c189847b03020962031c04105323a2c1138dc91ace0e64092404199920a6402082251cd602941958d6704d217bc7144041853201041c9838d044642542358f4d00c5010614c8e8b005e010423e8063054a3322020c2171b923a240bd80ad1b5500be6b3800b1caa0804020802f04ca332416a8e2880bf017c34141b99f8e002a0d0c29904d50666137827304ca39ac7468e29095e0c1209bc65f187d040e1a78e8680ff11b4237861323d1016e03f8c5e800f03f41d9832b000e068402d8263088a0712003c0fd208e001c4c0862f03720aa4814866f247a3bbc14c80a506920252010ca350192001c82381fb004226040338ba702260a442b9804f05320adc1148199020625f40f781368453411c01081fb05c204ec14d8595247a043481480451b6907be14c897d243210c47fd8cf702420f820e2d047000e032405283b305320e3c1b591fa83730cac8384199838a25820bac2990fd9040632f818c818702c478580c280a3115c32c8653065e170c321801f1dd246c430682ef00a2040407e8160826b139c050834f00ca012c19c40a1869e05d40508135095e199c07e82da82eb02841a784af201a15ec0ba855d07561c6c44482b707de062479f40a18142048e17d857a815f0cac0cf40a1895e0c1415b82bd03e602bc04e80a10146004c3ae86130c460b3a057c2bd03e6036415b84af060a04d47a680fd053247e4257857b015e06e4382806b016e14043ae4107a09e0944157804e808f011c111410385ee3fd200ec173003a08a2064c5c905ad014633585830746216415088f280170c54401885f0356002c02888f705520042028c00b0aea217c18a880303560324028890d0c66415415586c70d5a09dc1238011057a40a4779891881c30aac2ba90550d8e1ab413c86c50e6a1b2433e8633086a1124081815080a30144005857510be172418a8803035600442bd862f2052008c48c8199062a217c00585750b9215ec40181ab002218bc81489190806032402884071d010326028800b05da0b8c450867512010146005857510be0c5440181ab124644f40d786310e1e038433887390022452c88c81ef0b4a16140288486801724ac82380fd10be002c48682ab057a013a005c92b208e03f442f80112296013c14e892b208e22841158923086244f442f8315100606ac3cd87970c6a1d0c11c8ffb0246041c02880c9001614ac39880fd0a1a338a081c1030b5a156a115cf4305f608560a381d083f70a9c45e41c5926e08fc40e415f8b6a18fc78c407784e208844238225038a196400984e7057a0ae4321832d0e12061c901815f00ed073e24782530429035632c80130a4618ec26f84770442035429b820f039d035606a84e710210356291822508ee138c26f863b09ce07ec06a8667061e0af20fdc659002601ac29b81ce838f139c15e41c589ce2f1c15e41c183f636120cac4a50e9905b63708317221d034e11880d2815b13c484180ad0e51057e12980f9064d05767548d7d04ea39da0a7c15f0381053617c81a6829308840b28222804f009c0168b9c825b05747664125894a3bea054c611038902262c6816c80f701ec1884087805a02a201ac0350291020e16883248023021c0e8801101063f544924087810624947d380119252020c49280111fb2228a008c1470cb22014041892520061c2c0088083810624b404389030b620654451812d0481021e0ca845d0106189c49688a3010e022448789290cb22014385814f029a2482044c2ef02e624a47f781870c861e7c00e851d01121c244a7853305a6157c0758109865643b2043c1950679020e4948195114621840418397121d020e22e808b0c76148c044819508ba08ac04182fb0ca60a742e480868113196440283a31dd22452043c861032a228c32c880503521e843ce84650eda071c38781070212021c04486710c9a049439680fd018e0972115c5230b7210fc8c441858c8606120d3c0a503190656823892d08ba08ac402892902fa15dc00e890f085e0654385854b069e012a0cac195034d08ae32c892882fb)))) (q (q (ReplayFast.packedGroup 6 0x324a039c3db079a38540eb8e0a80a33f1c04d80730af6026c7de8bc70006014404f82b9069e01dc35480fd05de106c358409f81363ef45df8531178e000c028809f0a4a0bf41bf80b080a301447de817c8187099c1998d9e8153055c045409f814a027c7e38051069e3ef45e38003014203f40f1409f9f8e026e0e3805080cb012c1a980651cb2351c14c8e5b046a30c405282e480cf1a44347872d0c9627cc8414065869a012e02281e506962f12022c20103710086010818080830a640af403580ce000a014c1d90401006e151830a8027099c62f400599e63342001c1b90016000c02280768007002c292854b008a002c292800501f2089442382210006137c271812b0152006c69c801303d2077200dd0eb05a600d404d4005808a002c2928221108e480c0028029047e011400586530082241c03286db0746006a014c045002200a41898f430ca60b04061804a805300a41a7819b0006027c06b8159026a00442ec81c0813f066c008809f0381000e29280450005027e08880ed080a0b1400d40298022027c01480451f8e04d47a182c10187248c09b80e510bd027e014804b8186183409a402986263f1c0cd400380060892002c011000a23a4014800b00e615dc42888ef01ca2262014c00511d205140cd804b00c900160a28011008a3d0c0cd88e30a4a18dc0d8854b10a204fc2688029019e1d24002809e80970e8c02088e4800b101c32085250a96253c2a682c70a62138c0258811000a0aea041c0fd0191011600580450106035c82382f50195035e44c889d047e04da065c011010605642b881c105b20c0408f85b11fb22f4400d40838a4a011416c80730aee0bbc4528843113616c4041889f0a960d3c3544083802222942b88bd0808b004416c8185034a020c039832f05de068c0228571019618bc42e8505055e417c1b08916819700442b881a30c6a039421980d710aa03740658176808b004443180c30bda2414220804511f604341b0891c810706140a38151010607420a8c011030a0b6400d863507fe10c47bb916d0e1a04d42db8151019600a20d2c1a50579020e001808282b32444477823f0185047e47e88e1047e047a04fc09f02b106960c280730429068e0d181a501ad06160a3819b05f60742032c029033501467e3804b869e139c025881100a101067e384e70082061415e404189c6139c0ed8341003e139c020806483b70d3c7e341739fc63fb40314087852e021c62f402f9a76076a009c013005d041e0b98106800f05cc003402182e600820fbc173174d00ee0b9803a82bf004c0af41ef82e60a420ecc1730595006e0b9801a8153004c05441cf8026174a08bc013022d0716009875c822705cc08941c382e609420e0c173081d0676009851882ab05cc0aa4199802619920cac0130a01064e0b98db4830305cc43c417582e626020b6c0130b69059e00988f0817b05cc05e416182e6070a0adc1730fc105660b987fe828b05cc3fb413782e61f9a09ac1730ff9047e0b987fa820705cc3f440ef82e62022075c1731015039e0b9882c81af05cc3e940d582e6203a061c173100d02ee0b9880c802705cc00940b981861b3a045c101027501ce0458fc68007000c039808b85f6035430640738006139c7f08811038e014627381dc8007472c31d85251e1a3ef4292863b0cb2004c07785fd1e0a01cc0018fc709be0d3c22b83ab0672470404580ed00a20a7a039c0a11f8d017e1fb8f3080b301647ff83830692356c1a580471ab2357402f845f075a1ba43958379202a355a02fc293174635640678d2880b30a646b040478526011c14c8e84808f011c2838bcf1abe0a0c11284ef06f239d2023cd5f19e639c2014c05900be011c01480ea80bf3f1c2928fbb06b2011c01486590142017a02cc00119e6318c023c0290a4a089405c80010a4a011c6798d82808f02e400084a3008e059c1be80bb03261cbc39886d50d2a28bc02c8073000101662928fbb00b102ee6798d74808f02e40008047023d02e61a58fc680bf194c1aa817b009604d2023c029008e10847e385251f760d3c4a78c810c92029406b40478a4a0894014cfc70052017c08180b91afe36141ee804681733f1c02f810319e6011a02fc05f19e6039a039c4f31749017e01e8c631f8e14940008359007a08cc10b837919c6129485e8072808f3f1c292800106b200f4119802919be318c671841f004500a60148047070602ea014c0471f8e149405c810319e600a419a8001007a074c67186910e5a3bf41ba8cd6808f3f1c2928fbb18c600f419b80e7008e040c305838d00be425416482bd02d9039e631803d0a4a360c32882171a3613c413e8ba4817733cc00040739dfa04946e740479f8e0d2c292823b1f8e14dc2929057129e115c111839304c20834112834f0096144402380bb02b601ca023c04701ce02fa09ac161081d040e2578525044a040c182852508ae04d2081c525044a0d6488a40d185320e4a05ccc0719e62fcc61f803d186e0ad46148269180d026e09d81ff009d02462548194808b0b84022405b80b6319a044c19d08020fca031c4991dba0962029c063000200f414c8089116a014c10f8e7c811339ec6c18053096e17242bf855f04d238ea031c001007a05d2029c42501a1002602980090771010626282cd09d100f6000803d069603f40528299054a) (q (ReplayFast.packedGroup 6 0xb40d34051805a03f4028804e805b04240cd800199e600b4644805d001600c414c818f02c6000403e8c7280bb0d3c679829919a233cc00a8087031e074c0338cd2809b0c7c19082ef023500c600a8b8c805b099c0274015802a197c02f401580be00b400a803106a20b6c026829306060e0c1348ca107963272026c0150e8a00b6126802d0d020172016c01500a2017402681b9014200140328071005a28bc347864b0192018a038c05d06a20a6400a8051009a06e4032800b034203d40f8805f0142023c6668c7320ca1c8c3969015198e0df41834065853233cc669405f85320054112405d849a00c600a8281052500561a68351002a00c4152910100e1005600a83510532017406680a100ca33cc6698cd100be1c9c39182170d2a1cb4234812520d501961a8829900ba005406680a1011e01ec0e9868f0c9633cc02fc08f19a2002c83281f118e5017600a8cf300c900561268cf3010602ec00a805d0462028414c821719a631fc63980ad19a101761a8800b013a021402e4015809a06e413380150abe3e541a88299009a06e466984a50106017c66884db042e1c8c20c8c7e8107066c1a88299010502ee12686de810b03d40f5408388d63b140f54065809a0a34032405f99a21684666405184de04ea00dcfdf001f014400790250035003e007815680a304b4041812d001e017c028893a80bf04b406a894500a20392007c151001e0434062812d072e051a007c0bb03620c4c0a880850256038407582d905ea04d42d882ab20aa1b1c33886ad0aea017c51e8977027e0444214800f01b903ae0a885c9062604dc2b78137080615ec0998023004e3a02070c151025a06bc20b8716810b0bac0708150803704d400d80ef001621b4042886b10ce0cbc15980ea81df0314042886681d7060c432401b826a03ac04280ef129a251c0058fd5115e0cbc159893521a2006a077c085026a002c0628299128a095417d892f208e088412488a9040620ec170905b0db1021606a8051010903ae0758083025903ae09a81370c5e002c7ea832f0566060c07788a70356049a042c08312990146028813701aa055a028c051208e22b41cb886a80a3411c04280510c7244441588717208e1b2c8e7812a810b02ec0a2813702a20354202808502ae0374823832902550396041810c81ab020c086904701aa0146028884481ab002c12a8331017606cc08884050c6a0a6408586b5047215b421081be8107020c06a80e501d6055419186c90e26162a072c159029a03940814155835206d4081814d01d5020e09b8155010605440ab8245076204fc19f81448107020c0a8800b05820acc0bf811082ab020c0a6815702e20554067821882ab055c1749106828b0e8c0a2414b874e3c540824147a08e04aa076c0ed004e013a09ec195038904e60ae803d19b9024604881d2826704341748156825f09945de4027804e047e32f801d01f9009e01381910015009e1a88027069e19e4003402786a20d3c0134007800e05c208cc1bd02a9030e061804e820b1aec05ec2810275021621f8299205e04ca007ca3915da029409c81bb023205e421e816f001e429c88286b9017901461ff863508ba15cc0a381a90862041407e802307c21c342bd83370b6e04f40c080510ec233ba028c05103520a6421f838d010a052c097811e827b15ec0a380fd01920a6466e8cdf19c60d440288b91046e335a099c369039204cc21f9045027a0cfc85841b98332012a062c3ab080e3ebc07e82d108860a641c981b907563e9c31e8217018a0d3c85c835105be008401340c58bee031417841b988863e9c7d780fd027614ac7fa816a836f0d440db834d00b506de1338199809a0d44027806501da0f348398d4d009a33cc03240818102066203bc077051502661ca8098834b35e41368e32834715ec07cc023019215cc07c407788f6121a013c34900ee34ac0138d33053201cc6958f3b0da2192c18e81a309b615c41528d3680ef0d2467980771911068e14c80731e760c7436885c90c96136c2b8857b0045066e00a857a80a317cc1be818c80430144010410780a2041a003c051000d064e02881f68077014401d418580a207ba06dc05101b5044e0288112830301440e1415580a205520bec05110bd05de028912a82eb01440c9417180a206020b5c05123e5057e028817482b701448a4415980a2056a0abc051127105460288868828b014449e413f80a224fa073c05101cd04de02889488177014405d413580a224da096c051128504ae02888aa823f0144446411180a224c2086c051129503e602889c281bb01444a040d788de06dc23640cb846a2faa03cc0512165002e028800a80df01e4037407786a20a6432f8076813f04b41f2809b84d2015a03bc0770ada09d404d81ad18360ad48808c1d07ba308204dc07704da01cc04f809b056a08d46ee409f86aa026e03b82750ada01cc252817b10321a4c33086d501363d3c82e814702e2050204dcbb301160f748808bb680ef01cc2528077054a2eec04d8e0102f613cc36b866321fe3d3a04dc355046a384a03bc2a5184901ce6498073054a3852039c0731772324c018807680e7026c61180731a6a05ac7088fe30d261984125817a8137197c6494073869e01ca03bd0ed05b901ce1a58c9300e6197c1c940739c1e0d2c6ff8c9300ee01cc1c640778d16) (ReplayFast.packedGroup 6 0x4ec021816b010e005200ec02300020a6401b8217009600740128057024202b4016823100a500de0118001053200dc1a8801900ea01cc7a68020806f008c000829900ee411c2bd805a8047000414c8023044a01640528383004202340b54023857a0adc000803700d20d4403a81fd0046020a01bc217006e0e0c19d80210012019a034c337057a0adc000829900ee411c4bc857b00d2020c118808b00da02d408c8889027101de0218177010e0314042407380f62a842a38077012501a600c8177012d000601782bd056e00cc07e9047014a0a64039857b00d2063407e802722020cac8388979007a0004777808880d301a40fe8351069a1fba02ac1990089003e02a800e811b095c007400d844e0032003c227000d00060008f8e8043089c0104003844e000a045c0d3001d0166000805880b7000402d4087844e064a042c0bf001d020e113818480fb089c04a40758cf2003a038c0b7001d01b6036800e80df089c089406b81e6003a033c1ed001d0126000804880cb01ac0074035844e00d2031c22702e1017e113909c80bb1b3400740578002317a029c00118a501460008d46809b083c007404b800231b2023c0011a55010e0008c66807b0004697403b8002354201cc0011a2900ce0008c5680630004698402f8002349a016c001170500ae0008d36804b000462a401d800231aa00ac20b001d00260ef800e800b318c000c00b002a0004100834b000a33cc0048269031500260168e1f04de3862002c0150002080414c80050012085c679834b005a0054012801d025e012a012c02d1cb60994717401d869600ac1a7801d004a09946e084f10505009601284a503a61a44396834b005a38646df811d14fa079c0294009869e0d2c017826519e60054518802d003a00ac5de8e2f184e20640048692805f005406d40098cc2195c70c8c27023a031c004402b805a37641328de4803b00b41424005802a0004100834b19e6019c0168c98800300b40008005003a0d2c050875a803b00b40a18047054a0132002c299003a001401382a5005600cc018802e80670054862814e80630a6400e8005054a063c01281d30d261b54279802b000a085c152801d053200c41be84b2806300b401386b70282063c01281d30d261bb42468031139600f2018c0cf007900be679802d0cb500ae002801d004e0a941958015005641c40a7402b8532007400282a5031e33cc00a8a3103a61a4c330802b049600f2015c02d0d4d001600e802d00560004002402b814203c200ec001053200b400a8337069600ac01382a5022a009404886930dda00bc018801d070600f408780cf139500761a5802b007200540fe82990066155418f803f00860074177822306fe086c0cf4033853200041a5802b054a00cc016812880670d2c0158027054a137401c801503fa01548808001069600c4016810f069600cc13683cb1d7100ce0178015005a045402b8c2d0076156401981a4806300b435f402f805a180a015c34b00020a6402f8cfb094a00ac85b869106f21cb477e8cd880570a64000834b19f62fe41a5805f094a2064349866104963382011c2990af601bc7fc400180020a64186806280030004011802b054a197c189849f09a2005451880310632089c351402b805e008e000801509a215540fe80230cbe0c7c01c803f00860a6400e82ef044602bc1bf821a80470d2400081230045000614c802d000200ac02882a50eb50146016801504120144043807100ba0192015c001005a0054015834900ea0a9404f80a90e820e0c7f183c70a3e1a4c067845f042101d6000829900c701c4031806480e309a409d4065805a3292031c051005a0094104805d916a05ca015c18d00030054268800100560d72018c02d0ed100be14c8031002a021c234868f0c961a4c36a8bdb047a334a015c02b0cbe00ac01c801509a207f401780558532088c11780f3039a065c05f80c502c100be14c802b054a001c0168073046a06b2015c00100460054268802b006e0e0c1bc809d09a612dc181801509a207f4102811701ae0084358402b802a134414c822309a600545bb84690d221cb434680df04060004011830309a207f424f8299005e00ac03180651dfa155c0718b8f212a0afc0e5827b211d00ae0008023060615b42688055002a07f414e908f1dde00ac0b8815f01ce05d407d40558532032c039402f801e0c2400a8b7708d21a4439686930cc213440fe81d5005a01c4031805d16f2420c01784d509d613b4116859f0b2e0152038c01516ee11a4347864b005a08f46524023893e0a6401680150126025c0a98023051242da000c349004e00047a68015010e11a4348872d0d261b5424f829901a2085c0388bdb00c62e140648a7c80e3334c2a28c7e806333cc018406784ca013a032c0151725018e00a8b9880bf00545cb405d802a2e52028c02d002a022c1348b86809b00b413a809a805b002c028802d0696005410081fd0aaa1a0402e804d13a602f202ec18d00a200b41a580150402155402681fc80a3002c016834b002a093a017c0a701560232016c00b005a00bc028829900ba028400a858f04ae420202ec051005a02f4074847f00e900be0058051053200b4006805d002a07f4050814b00be09fa006c31b050e084c333810501d243b4006802e80bf0acc0c2405d81d211fc112405180a2))) (q (q (ReplayFast.packedGroup 4 0x1384272802902ca085c7858039033a1bca003c003000e03b2002c001000600141a784af1e9a0c1401e802f006205ec22f886f00fe0ab2002c00d00020d2c0138004801b00cc0008003069e01240be806303f200240274005807a011c1ed802a8007000c080800301fe0012001c001069e000a002c00101b200140808005001a0a64000834b014a0cac00b82b703e61394084807d00e2019409e400d81fa001600082bd03e60d2c14c803300ae012c0168053000a033c3004003800202841a5805a800300040a680fd00060034000860d0af606da006c0450007000414c80110066003c7a1822100060acc0c68177002a010c804857b06a20d2402f81fd001a04c200ac0f9043a052a008c0010036002c159800f1e860044840801506a205dc16d40158002006c00582b30022420414c800f031a42e42bd80151e7e06240c38f43044207f400c80a300d6081c07b401982c607f200ac383096e05b47a240118002002c00782b300360e9c12d848b090a010407c400f85f6068a000c07900010026059800910dd001e008840302f9000602a82bd056e000414c801501fa0cac15290ed0766001c0a480a502ce0894007804d0972073a00ac2bd056e000400e801506a2006403a81fd074e008401a828f018215ea00ac299003a08841128001014a) (ReplayFast.packedGroup 2 0x2c0018001000a02c4197834b053205a406180130bca041c06780988017000c02740058006001403c819880133c247858710800f0004001834b05320e341118503010100160028101001900160028003000e01bc005800903f1001e006832b007e000c000834b053206e401d8051094613cc369872d000e)) (q (ReplayFast.packedGroup 1 0xd6c354819903c20bbc006815b000e159c05c8217001222242fd400d800a000c005801f033201740ad400b8016000c17f80048017002c08f80048017) (ReplayFast.packedGroup 0 0x60014306857b0002002c00f84e500c207d400280030582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23783 : (runProg 6 (evenMask 217) (s23783,get4 s23783 0) p23783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h42 h56 h76 h82 h86 h88 h90 h99 h100 h102 h104 h106 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s23783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4780 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6063,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u42 Z2255 42),(R Z6905 u82 82),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3229,(R Z7530 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5033 u56 56) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,(R Z6212 u82 82),Z1362,Z1362⟩,⟨(R u113 Z2525 113),(R Z7077 u10 10),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z7726,Z3460,Z3460⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5255 u20 20) u56 56),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1549 u90 90),Z6562,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2743 113),(R Z7177 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R u15 Z735 15),(R (R Z5750 u56 56) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1967 102),Z6726,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z7275 u82 82) u104 104),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,Z4174⟩⟩,⟨⟨⟨Z35,Z4855,Z35,Z35⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z6108 u10 10),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2348,(R Z6955 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z7581 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z5070 u20 20) u56 56),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1397 26),Z6272,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2546 49),(R Z7103 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3543,Z7768,Z3543,Z3543⟩⟩,⟨⟨(R Z587 u10 10),(R (R Z5305 u20 20) u124 124),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1645,Z6624,Z1645,Z1645⟩,⟨(R u102 Z2793 102),(R Z7199 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3794⟩,⟨⟨Z758,Z5853,Z758,Z758⟩,⟨(R Z2027 u104 104),(R Z6752 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3091,Z7321,Z3091,Z3091⟩,(R (R Z4247 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4903 u124 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z6148 u10 10),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2383 102),Z6996,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3298 127),Z7626,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z356,Z5166,Z356,Z356⟩,⟨Z1468,(R Z6382 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2622 113),(R Z7125 u10 10),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,Z7850,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z659 79),(R Z5500 u56 56),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 (R u99 Z1798 99) 100),Z6656,(R u100 (R u99 Z1798 99) 100),(R u100 (R u99 Z1798 99) 100)⟩,⟨(R u127 Z2852 127),(R Z7223 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩,⟨⟨(R u79 Z794 79),(R Z5871 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6815,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3164 127),Z7424,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4638 u56 56)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1287,(R Z6176 u82 82),Z1287,Z1287⟩,⟨Z2472,(R (R Z7045 u10 10) u82 82),Z2472,Z2472⟩,⟨Z3378,(R Z7668 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z406,(R Z5210 u20 20),Z406,Z406⟩,⟨(R u26 Z1506 26),Z6514,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u100 Z2683 100),(R (R Z7155 u10 10) u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3684⟩,⟨⟨Z711,(R Z5660 u56 56),Z711,Z711⟩,⟨(R Z1892 u38 38),Z6688,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),(R Z7246 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4038 u56 56)⟩,⟨⟨Z949,Z6015,Z949,Z949⟩,⟨(R u42 (R Z2162 u10 10) 42),Z6873,(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨Z3209,(R Z7500 u88 88),Z3209,Z3209⟩,(R (R Z4748 u56 56) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),Z6083,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6911 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3237 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z258,(R (R Z5045 u76 76) u124 124),Z258,Z258⟩,⟨Z1370,(R Z6218 u82 82),Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R (R Z7085 u10 10) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7751 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z517 15),(R Z5262 u20 20),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6568,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7183 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R Z5825 u56 56),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6736 u10 10),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z3025 63),(R Z7279 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4194 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,(R (R Z6116 u10 10) u88 88),Z1130,Z1130⟩,⟨(R u42 Z2354 42),(R Z6964 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3261 127),(R Z7590 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z309 15),Z5098,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,Z6310,Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R Z7107 u10 10),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R Z7826 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R Z591 u10 10),(R (R (R Z5310 u20 20) u56 56) u124 124),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1654 u88 88),(R Z6632 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7204 u82 82) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3810⟩,⟨⟨(R u15 Z762 15),(R Z5857 u56 56),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),(R Z6761 u82 82),(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨Z3097,Z7352,Z3097,Z3097⟩,Z4470⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4910 u76 76),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u26 Z1236 26),(R Z6154 u10 10),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z2394 102),(R Z7017 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,Z7631,Z3317,Z3317⟩⟩,⟨⟨Z366,Z5178,Z366,Z366⟩,⟨Z1478,Z6411,Z1478,Z1478⟩,⟨(R u113 Z2633 113),(R (R Z7130 u10 10) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R Z692 u10 10),(R (R Z5506 u56 56) u124 124),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6664,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R Z2907 u88 88),(R Z7230 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5960 u10 10),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2135 u97 97),Z6824,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3177,(R Z7446 u104 104),Z3177,Z3177⟩,(R Z4710 u56 56)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4963 u56 56) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1293 26),(R Z6184 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2478,(R (R Z7049 u10 10) u82 82),Z2478,Z2478⟩,⟨Z3397,Z7681,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z440 65),(R Z5218 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1513 26),Z6540,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2695 u124 124),(R Z7159 u10 10),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3690⟩,⟨⟨Z716,(R Z5702 u56 56),Z716,Z716⟩,⟨(R u102 Z1899 102),Z6696,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2958 113),(R Z7251 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4074 u76 76)⟩,⟨⟨Z965,Z6024,Z965,Z965⟩,⟨(R u99 Z2217 99),(R (R Z6884 u10 10) u82 82),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3215,(R Z7506 u88 88),Z3215,Z3215⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),Z6091,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2319,(R Z6916 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3248 127),(R Z7564 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5051 u56 56) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1382,(R Z6230 u82 82),Z1382,Z1382⟩,⟨(R u113 Z2536 113),(R (R Z7091 u10 10) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3491,Z7755,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z550 79),(R Z5267 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6610,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7187 u82 82),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3761⟩,⟨⟨(R u79 Z747 79),(R Z5829 u56 56),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1975 102),(R (R Z6741 u10 10) u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3061 127),(R Z7284 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4222 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4894,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,(R Z6130 u10 10),Z1168,Z1168⟩,⟨(R u42 Z2361 42),Z6972,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3267 63),Z7596,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5124 u56 56),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1413,Z6336,Z1413,Z1413⟩,⟨(R u113 Z2570 113),(R Z7112 u10 10),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3574,(R Z7832 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z634 15),(R Z5440 u56 56),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6640 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z7211 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3817⟩,⟨⟨(R u15 Z766 15),(R Z5861 u56 56),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2084 42),(R Z6795 u88 88),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3128 63),Z7389,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4510⟩⟩,⟨⟨⟨Z152,(R (R Z4922 u20 20) u76 76),Z152,Z152⟩,⟨Z1273,(R Z6160 u10 10),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7033,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,Z7642,Z3351,Z3351⟩⟩,⟨⟨Z373,Z5186,Z373,Z373⟩,⟨Z1495,Z6434,Z1495,Z1495⟩,⟨Z2647,(R Z7134 u10 10),Z2647,Z2647⟩,Z3633⟩,⟨⟨(R Z696 u10 10),(R Z5606 u124 124),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6674,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7236 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5991,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2141 42),Z6838,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3197,Z7480,Z3197,Z3197⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4988 u56 56) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1301 26),(R Z6195 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2503,(R Z7057 u10 10),Z2503,Z2503⟩,⟨Z3434,Z7694,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z449 65),(R Z5236 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1529,Z6548,Z1529,Z1529⟩,⟨(R u49 Z2707 49),(R Z7164 u10 10),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨Z721,Z5727,Z721,Z721⟩,⟨Z1917,Z6703,Z1917,Z1917⟩,⟨(R u26 Z2978 26),(R Z7255 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨Z1004,(R Z6034 u82 82),Z1004,Z1004⟩,⟨Z2242,(R Z6891 u10 10),Z2242,Z2242⟩,⟨Z3221,(R Z7511 u88 88),Z3221,Z3221⟩,(R Z4765 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4838,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1111 86),Z6100,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2343,(R Z6947 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z7568,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z5058 u20 20),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1392,Z6246,Z1392,Z1392⟩,⟨(R u49 Z2542 49),(R Z7097 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,Z7761,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5300 u20 20) u56 56),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,Z6615,Z1629,Z1629⟩,⟨(R u86 Z2788 86),(R Z7192 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3765⟩,⟨⟨(R u79 Z751 79),(R Z5833 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u35 35),(R Z6746 u10 10),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z3085,(R Z7289 u82 82),Z3085,Z3085⟩,(R (R Z4242 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4899 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),(R Z6140 u10 10),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2376 102),Z6987,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3274 63),(R Z7614 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z343 79),Z5137,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z6363 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2593 u82 82),(R Z7118 u10 10),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3589,Z7841,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z648 79),(R Z5461 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6651 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z7215 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩,⟨⟨(R u79 Z787 79),(R (R Z5866 u56 56) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2121,(R Z6804 u88 88),Z2121,Z2121⟩,⟨(R u127 Z3153 127),(R Z7399 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4542 u56 56)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4929 u20 20) u76 76),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R Z6166 u10 10),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7040 u10 10) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5190 u56 56) u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1500,Z6494,Z1500,Z1500⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7149 u10 10),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3661⟩,⟨⟨Z704,(R Z5644 u56 56),Z704,Z704⟩,⟨(R u100 Z1860 100),Z6682,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2940 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3978⟩,⟨⟨(R Z938 u20 20),Z6008,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2148 42),Z6847,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3201,(R Z7491 u88 88),Z3201,Z3201⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5009 u56 56) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R (R Z6207 u82 82) u104 104),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R u49 Z2510 49),(R Z7063 u10 10),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z7714 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5245 u20 20) u124 124),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u86 Z1540 86),Z6556,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2732 113),(R Z7169 u10 10),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3718⟩,⟨⟨(R u15 Z727 15),(R Z5744 u56 56),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1957 102),Z6718,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7269 u82 82),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z4142⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6050,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2248,(R Z6898 u10 10),Z2248,Z2248⟩,⟨Z3225,(R Z7521 u88 88),Z3225,Z3225⟩,(R Z4771 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4781 u20 20) u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z6071,Z1023,Z1023⟩,⟨(R u42 Z2258 42),(R Z6907 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3232 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z244,(R Z5042 u76 76),Z244,Z244⟩,⟨Z1364,(R Z6214 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2526 113),(R (R Z7082 u10 10) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,Z7729,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5256 u20 20) u124 124),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6563,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R Z7178 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u15 Z737 15),(R Z5751 u56 56),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1968 102),(R (R Z6731 u10 10) u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,(R (R Z7276 u82 82) u104 104),Z3018,Z3018⟩,(R Z4178 u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4856 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z6110 u10 10),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u42 Z2349 42),(R Z6957 u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3257 127),Z7583,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5071 u20 20) u124 124),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1398 26),Z6276,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2547 49),(R Z7104 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R Z7822 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z5307 u20 20) u56 56),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1648,Z6627,Z1648,Z1648⟩,⟨(R u86 Z2794 86),(R Z7200 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3795⟩,⟨⟨(R u15 Z759 15),(R Z5854 u56 56),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2039,(R Z6753 u82 82),Z2039,Z2039⟩,⟨Z3094,Z7331,Z3094,Z3094⟩,(R Z4250 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4904 u20 20) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R Z6150 u10 10),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2388 102),Z6998,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3299 127),Z7627,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z359,Z5167,Z359,Z359⟩,⟨Z1469,(R Z6388 u88 88),Z1469,Z1469⟩,⟨(R u113 (R u99 Z2623 99) 113),(R Z7126 u10 10),(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3614,Z7852,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z660 79),(R Z5503 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6659,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2855,(R Z7226 u82 82),Z2855,Z2855⟩,Z3868⟩,⟨⟨(R Z810 u76 76),(R (R Z5872 u56 56) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6817,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3165 127),Z7439,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4682 u56 56)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4936 u20 20) u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1289 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2475,(R (R (R Z7046 u10 10) u82 82) u104 104),Z2475,Z2475⟩,⟨Z3380,(R Z7672 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z426 1),(R Z5211 u20 20),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1507 26),Z6516,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u100 Z2685 100),(R (R Z7156 u10 10) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3686⟩,⟨⟨Z713,Z5662,Z713,Z713⟩,⟨(R Z1893 u38 38),Z6691,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),(R Z7247 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4046⟩,⟨⟨Z950,Z6016,Z950,Z950⟩,⟨Z2189,Z6876,Z2189,Z2189⟩,⟨Z3210,(R Z7501 u88 88),Z3210,Z3210⟩,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4802,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1051 86),Z6084,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2295,(R Z6912 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R Z7555 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z5046 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1371,(R Z6220 u82 82),Z1371,Z1371⟩,⟨(R u113 Z2531 113),(R (R (R Z7088 u10 10) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7752 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z518 15),(R Z5264 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7184 u82 82),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3758⟩,⟨⟨(R u79 Z744 79),(R Z5826 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6737 u10 10),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z3037 63),(R Z7280 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4202 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4890,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,(R Z6118 u10 10),Z1136,Z1136⟩,⟨(R u42 Z2355 42),Z6967,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3263 127),Z7592,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z5099 u56 56),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1406 26),Z6311,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2551 49),(R Z7108 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3563,(R Z7828 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z618,(R (R Z5311 u20 20) u56 56),Z618,Z618⟩,⟨Z1655,(R Z6635 u104 104),Z1655,Z1655⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z7205 u82 82) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3811⟩,⟨⟨(R u15 Z763 15),(R Z5858 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6763 u82 82),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3124,(R Z7355 u104 104),Z3124,Z3124⟩,Z4498⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4913 u76 76),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u26 Z1241 26),(R Z6155 u10 10),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2397 u106 106),(R Z7019 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3320,Z7632,Z3320,Z3320⟩⟩,⟨⟨Z369,(R Z5180 u56 56),Z369,Z369⟩,⟨Z1479,(R Z6423 u104 104),Z1479,Z1479⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z7131 u10 10),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,Z3619⟩,⟨⟨(R Z693 u10 10),(R Z5507 u56 56),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u100 (R u99 Z1847 99) 100),Z6667,(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7231 u82 82) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2137 42),(R Z6832 u104 104),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3194,Z7450,Z3194,Z3194⟩,Z4718⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4964 u76 76) u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1295 26),(R Z6186 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2479,(R (R Z7050 u10 10) u82 82),Z2479,Z2479⟩,⟨Z3399,(R Z7690 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5219 u20 20) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,(R Z6543 u104 104),Z1516,Z1516⟩,⟨(R u49 Z2701 49),(R Z7160 u10 10),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3691⟩,⟨⟨Z717,(R (R Z5705 u56 56) u124 124),Z717,Z717⟩,⟨(R u102 Z1900 102),Z6698,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2961,(R Z7252 u82 82),Z2961,Z2961⟩,(R Z4078 u76 76)⟩,⟨⟨Z966,Z6028,Z966,Z966⟩,⟨(R u99 Z2223 99),(R (R Z6887 u10 10) u88 88),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3216,(R Z7507 u88 88),Z3216,Z3216⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4834,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),Z6095,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2321,Z6922,Z2321,Z2321⟩,⟨(R u127 Z3249 127),(R Z7565 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5052 u76 76) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1388,(R Z6231 u82 82),Z1388,Z1388⟩,⟨(R u113 Z2538 113),(R (R Z7093 u10 10) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7758,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5289 u20 20) u56 56),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,Z6611,Z1606,Z1606⟩,⟨(R u102 Z2782 102),(R (R Z7188 u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3762⟩,⟨⟨(R u79 Z748 79),(R Z5830 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6742 u10 10),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z3062 127),(R Z7285 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4230 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4895 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1174,(R Z6131 u10 10),Z1174,Z1174⟩,⟨Z2364,(R Z6975 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3268 63),Z7609,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5125 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1425,(R Z6350 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2572 113),(R Z7113 u10 10),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z645 79),(R Z5441 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6643 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),(R (R Z7212 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3830⟩,⟨⟨(R u15 Z767 15),(R Z5863 u56 56),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2089 42),(R Z6796 u88 88),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3140 63),Z7390,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4530⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4924 u20 20) u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1274,(R Z6162 u10 10),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7037 u10 10) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7644,Z3352,Z3352⟩⟩,⟨⟨Z375,(R Z5187 u56 56),Z375,Z375⟩,⟨Z1496,Z6448,Z1496,Z1496⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7135 u10 10),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3635⟩,⟨⟨(R Z697 u10 10),Z5628,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6675,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨(R u49 Z2920 49),(R Z7237 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3883⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6000,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2142 42),(R Z6841 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3198,Z7482,Z3198,Z3198⟩,(R (R Z4734 u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4989 u76 76) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1303 26),(R Z6196 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2504 u104 104),(R Z7058 u10 10),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3437,Z7696,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z450 65),(R Z5239 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,Z6551,Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z7165 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3708⟩,⟨⟨Z722,(R Z5729 u56 56),Z722,Z722⟩,⟨(R Z1923 u97 97),Z6711,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z7256 u82 82),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,(R Z4118 u76 76)⟩,⟨⟨Z1005,(R Z6035 u82 82),Z1005,Z1005⟩,⟨(R u42 Z2243 42),(R (R Z6894 u10 10) u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3222,(R Z7512 u88 88),Z3222,Z3222⟩,(R Z4766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4845,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1112 86),(R (R Z6102 u10 10) u82 82),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2344,(R Z6948 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z7571 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z5061 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1393,Z6256,Z1393,Z1393⟩,⟨(R u49 Z2543 49),(R (R Z7100 u10 10) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,Z7762,Z3517,Z3517⟩⟩,⟨⟨Z583,(R (R Z5301 u20 20) u124 124),Z583,Z583⟩,⟨Z1630,Z6616,Z1630,Z1630⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z7195 u82 82) u104 104),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3767⟩,⟨⟨(R u79 Z754 79),Z5834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2003 u35 35),(R Z6747 u10 10),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z3086,(R Z7290 u82 82),Z3086,Z3086⟩,(R (R Z4243 u20 20) u56 56)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4900,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1180 u88 88),(R (R Z6143 u10 10) u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2377,Z6991,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R Z7616 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5140,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6364 u88 88),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2594,(R Z7120 u10 10),Z2594,Z2594⟩,⟨Z3591,Z7845,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z656 79),Z5463,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6652 u104 104),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u127 Z2847 127),(R Z7216 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩,⟨⟨(R u79 Z788 79),(R Z5867 u56 56),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,(R Z6805 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3154 127),(R Z7406 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4931 u20 20) u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1283 u90 90),(R Z6167 u10 10),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7041 u10 10) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5191 u56 56),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1501 26),Z6495,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R Z7151 u10 10),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,Z3663⟩,⟨⟨Z707,(R Z5647 u56 56),Z707,Z707⟩,⟨(R u100 Z1864 100),Z6683,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2943 113),(R Z7243 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3982 u20 20)⟩,⟨⟨(R Z940 u20 20),Z6010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2150 42),(R Z6864 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3202,(R (R Z7494 u88 88) u104 104),Z3202,Z3202⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5010 u76 76) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R Z6208 u82 82) u104 104),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z7067 u10 10),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3454,(R Z7716 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5246 u20 20),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u86 Z1541 86),Z6557,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2733 113),(R Z7170 u10 10),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3719⟩,⟨⟨(R u15 Z730 15),Z5746,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1958 102),Z6719,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z7272 u82 82) u104 104),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,Z4146⟩,⟨⟨(R (R Z1018 u82 82) u88 88),Z6052,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2249,(R Z6900 u10 10),Z2249,Z2249⟩,⟨Z3226,(R (R Z7524 u88 88) u104 104),Z3226,Z3226⟩,(R Z4772 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4782 u20 20) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1045 u22 22),(R Z6075 u104 104),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2261,(R Z6909 u82 82),Z2261,Z2261⟩,⟨(R u63 Z3233 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z247,(R Z5043 u76 76),Z247,Z247⟩,⟨Z1366,(R Z6215 u82 82),Z1366,Z1366⟩,⟨(R u113 Z2527 113),(R (R Z7083 u10 10) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,Z7730,Z3463,Z3463⟩⟩,⟨⟨Z512,(R Z5257 u20 20),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6564,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R (R Z7181 u82 82) u104 104),Z2750,Z2750⟩,Z3741⟩,⟨⟨(R u15 Z741 15),Z5823,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1969 102),(R Z6733 u10 10),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3023 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4857 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z6112 u10 10),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2351,(R Z6958 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z7584,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5072 u20 20),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1400,Z6280,Z1400,Z1400⟩,⟨(R u49 Z2548 49),(R Z7105 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R Z7824 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z5308 u20 20) u124 124),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1651,Z6628,Z1651,Z1651⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z7202 u82 82) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3799⟩,⟨⟨(R u15 Z760 15),(R Z5855 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R Z6757 u82 82) u104 104),(R (R (R Z2051 u36 36) u38 38) u56 56),(R (R (R Z2051 u36 36) u38 38) u56 56)⟩,⟨Z3095,Z7338,Z3095,Z3095⟩,(R Z4358 u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4906 u76 76),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z6151 u10 10),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u102 Z2389 102),Z6999,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3300 127),Z7629,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z363,(R Z5169 u56 56),Z363,Z363⟩,⟨Z1470,(R Z6396 u88 88),Z1470,Z1470⟩,⟨(R u113 Z2624 113),(R Z7127 u10 10),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩,⟨⟨Z669,(R Z5504 u124 124),Z669,Z669⟩,⟨(R u100 (R u99 Z1800 99) 100),Z6660,(R u100 (R u99 Z1800 99) 100),(R u100 (R u99 Z1800 99) 100)⟩,⟨Z2886,(R Z7227 u82 82),Z2886,Z2886⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5954,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6819,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3166 127),Z7443,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4694⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4953 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1290 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2476,(R (R Z7047 u10 10) u82 82),Z2476,Z2476⟩,⟨Z3393,Z7679,Z3393,Z3393⟩⟩,⟨⟨(R u65 Z434 65),(R Z5214 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,Z6538,Z1510,Z1510⟩,⟨(R u100 Z2689 100),(R (R Z7157 u10 10) u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3688⟩,⟨⟨Z714,(R Z5684 u56 56),Z714,Z714⟩,⟨(R Z1894 u38 38),Z6694,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7249 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4050 u76 76)⟩,⟨⟨Z951,Z6019,Z951,Z951⟩,⟨Z2212,Z6877,Z2212,Z2212⟩,⟨Z3212,(R Z7502 u88 88),Z3212,Z3212⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4810 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),Z6087,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2300,(R Z6913 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3242 63),(R Z7558 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5048 u56 56) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1375,(R Z6222 u82 82),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R (R Z7089 u10 10) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R Z7753 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5265 u20 20) u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6607,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7185 u82 82),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3759⟩,⟨⟨(R u79 Z745 79),Z5827,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6738 u10 10),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3056 127),(R Z7281 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4206 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4891 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R Z6120 u10 10),Z1155,Z1155⟩,⟨Z2358,Z6968,Z2358,Z2358⟩,⟨Z3264,Z7593,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R Z5100 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1407 26),Z6330,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2568 113),(R Z7110 u10 10),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3566,(R Z7829 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5312 u20 20) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),(R Z6636 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2806,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2806,Z2806⟩,Z3813⟩,⟨⟨(R u15 Z764 15),Z5859,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6793 u88 88),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,⟨(R u63 Z3126 63),Z7359,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4502 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R Z4918 u56 56) u76 76),Z141,Z141⟩,⟨(R u26 Z1242 26),(R Z6156 u10 10),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7021 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,Z7633,Z3321,Z3321⟩⟩,⟨⟨Z370,Z5183,Z370,Z370⟩,⟨Z1480,Z6430,Z1480,Z1480⟩,⟨(R u113 Z2635 113),(R Z7132 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R Z694 u10 10),(R Z5508 u124 124),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6671,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7232 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5980,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2138 42),Z6834,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3195,Z7451,Z3195,Z3195⟩,(R (R Z4722 u56 56) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4965 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1297 26),(R Z6190 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2501 u104 104),(R (R Z7051 u10 10) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3432,Z7691,Z3432,Z3432⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5220 u20 20) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1519 26),(R Z6544 u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2705 49),(R Z7162 u10 10),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3694⟩,⟨⟨Z718,(R Z5706 u56 56),Z718,Z718⟩,⟨(R u102 Z1901 102),Z6699,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2965,(R Z7253 u82 82),Z2965,Z2965⟩,(R Z4106 u76 76)⟩,⟨⟨Z967,(R Z6030 u10 10),Z967,Z967⟩,⟨(R u99 Z2224 99),(R Z6889 u10 10),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3218,(R Z7508 u88 88),Z3218,Z3218⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4835 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z6098,Z1075,Z1075⟩,⟨Z2326,Z6936,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R Z7566 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z275,(R (R (R Z5054 u56 56) u76 76) u124 124),Z275,Z275⟩,⟨Z1389,(R Z6232 u82 82),Z1389,Z1389⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z7094 u10 10) u88 88),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3496,Z7759,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5290 u20 20) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1624,Z6612,Z1624,Z1624⟩,⟨(R u86 Z2783 86),(R Z7190 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3763⟩,⟨⟨(R u79 Z749 79),Z5831,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z6743 u10 10),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z7286 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4238 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4897,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1176 u88 88),(R Z6132 u10 10),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2367 42),Z6977,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3270 63),Z7611,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z335 79),Z5127,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z6354 u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2573 113),(R Z7115 u10 10),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,Z7836,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z646 79),Z5442,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6647 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2840 127),(R (R Z7213 u82 82) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩,⟨⟨(R u15 Z768 15),(R Z5864 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2102,(R Z6801 u88 88),Z2102,Z2102⟩,⟨(R u127 Z3151 127),Z7391,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4534⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4925 u20 20) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1277,(R Z6163 u10 10),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7038 u10 10) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R Z7645 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z377,(R Z5188 u124 124),Z377,Z377⟩,⟨Z1497,Z6454,Z1497,Z1497⟩,⟨(R (R Z2669 u20 20) u56 56),(R Z7136 u10 10),(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,Z3639⟩,⟨⟨Z702,(R Z5629 u56 56),Z702,Z702⟩,⟨(R u100 Z1858 100),Z6676,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2921 49),(R Z7238 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨Z917,(R Z6003 u104 104),Z917,Z917⟩,⟨(R u42 Z2144 42),Z6842,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3199,(R Z7489 u88 88),Z3199,Z3199⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4999 u56 56) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1306 26),(R Z6203 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2505 u104 104),(R (R Z7061 u10 10) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3439,Z7709,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z452 65),(R Z5243 u20 20),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1534 86),Z6552,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2727 113),(R Z7166 u10 10),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3715⟩,⟨⟨Z723,Z5738,Z723,Z723⟩,⟨(R u102 Z1955 102),Z6712,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R Z7265 u82 82) u104 104),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,(R Z4122 u20 20)⟩,⟨⟨Z1006,(R Z6036 u82 82),Z1006,Z1006⟩,⟨(R u42 Z2245 42),(R Z6896 u10 10),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3223,(R (R Z7515 u88 88) u104 104),Z3223,Z3223⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4846 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1122 86),(R (R Z6104 u10 10) u82 82),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2345,(R Z6949 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z7577,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z5062 u20 20),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1394,Z6264,Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R Z7101 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,Z7765,Z3519,Z3519⟩⟩,⟨⟨Z585,(R Z5302 u20 20),Z585,Z585⟩,⟨Z1631,Z6619,Z1631,Z1631⟩,⟨(R u102 Z2791 102),(R Z7197 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3769⟩,⟨⟨(R u79 Z755 79),(R (R Z5835 u56 56) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u99 Z2015 99),(R (R Z6750 u82 82) u88 88),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z3087,(R Z7291 u82 82),Z3087,Z3087⟩,(R (R Z4245 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4901 u56 56) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z6144 u10 10) u104 104),Z1181,Z1181⟩,⟨Z2378,Z6993,Z2378,Z2378⟩,⟨(R u127 Z3293 127),(R Z7617 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z349,(R Z5145 u56 56),Z349,Z349⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6371 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2598 49),(R (R Z7121 u10 10) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,Z7846,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z657 79),(R Z5485 u56 56),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6654,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u127 Z2849 127),(R (R Z7220 u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3863⟩,⟨⟨(R u79 Z792 79),(R (R Z5869 u56 56) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2125,Z6808,Z2125,Z2125⟩,⟨(R u127 Z3162 127),Z7412,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4550⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4933 u20 20) u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1285 u90 90),(R Z6168 u10 10),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2454,(R (R Z7042 u10 10) u82 82),Z2454,Z2454⟩,⟨Z3373,Z7651,Z3373,Z3373⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5192 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1503,Z6503,Z1503,Z1503⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R Z7153 u10 10) u104 104),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩,Z3670⟩,⟨⟨Z709,(R (R Z5650 u56 56) u124 124),Z709,Z709⟩,⟨(R (R u100 Z1870 100) u104 104),Z6686,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2946 113),(R Z7244 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4006⟩,⟨⟨(R Z941 u20 20),Z6011,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2153 42),(R Z6868 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3203,(R Z7498 u88 88),Z3203,Z3203⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5030 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1349,(R Z6210 u82 82),Z1349,Z1349⟩,⟨(R u49 Z2518 49),(R Z7071 u10 10),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7717 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z5247 u20 20),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1542,Z6558,Z1542,Z1542⟩,⟨(R u113 Z2738 113),(R Z7171 u10 10),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3724⟩,⟨⟨(R u15 Z731 15),(R Z5747 u56 56),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1959 102),Z6720,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z7273 u82 82) u104 104),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,Z4166⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6054,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2252,(R Z6901 u82 82),Z2252,Z2252⟩,⟨Z3227,(R Z7526 u88 88),Z3227,Z3227⟩,(R Z4773 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4783 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u22 22),Z6082,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2273 100),(R (R Z6910 u82 82) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3235 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z249,(R (R Z5044 u56 56) u76 76),Z249,Z249⟩,⟨Z1369,(R Z6216 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R (R Z7084 u10 10) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,(R Z7749 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z513 15),(R Z5260 u20 20),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6567,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z7182 u82 82),Z2753,Z2753⟩,Z3749⟩,⟨⟨(R u79 Z742 79),Z5824,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1970 102),(R Z6735 u10 10),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z3024 63),(R Z7278 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z6114 u10 10) u88 88),Z1129,Z1129⟩,⟨Z2352,Z6961,Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z7587,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5089,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,Z6292,Z1401,Z1401⟩,⟨(R u49 Z2549 49),(R Z7106 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3551,(R Z7825 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z590,(R Z5309 u20 20),Z590,Z590⟩,⟨(R Z1653 u88 88),(R Z6631 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2797 86),(R (R Z7203 u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3800⟩,⟨⟨(R u15 Z761 15),Z5856,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6759 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3096,Z7348,Z3096,Z3096⟩,(R Z4458 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4908 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z6152 u10 10),Z1235,Z1235⟩,⟨Z2390,Z7000,Z2390,Z2390⟩,⟨(R Z3316 u124 124),Z7630,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z365,(R Z5170 u124 124),Z365,Z365⟩,⟨Z1471,Z6410,Z1471,Z1471⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z7129 u10 10),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3616⟩,⟨⟨Z671,Z5505,Z671,Z671⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6663,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R Z2906 u104 104),(R Z7228 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5956,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6822 u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3175,Z7445,Z3175,Z3175⟩,(R Z4698 u56 56)⟩⟩,⟨⟨⟨Z194,(R Z4962 u76 76),Z194,Z194⟩,⟨(R u26 Z1292 26),(R Z6182 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2477,(R (R Z7048 u10 10) u82 82),Z2477,Z2477⟩,⟨Z3395,Z7680,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z437 65),(R Z5216 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1512 26),Z6539,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u100 Z2692 100),(R Z7158 u10 10),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3689⟩,⟨⟨Z715,(R Z5695 u56 56),Z715,Z715⟩,⟨(R Z1896 u38 38),Z6695,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4054 u20 20) u76 76)⟩,⟨⟨Z952,Z6023,Z952,Z952⟩,⟨(R Z2214 u35 35),Z6882,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3214,(R (R Z7505 u88 88) u104 104),Z3214,Z3214⟩,(R Z4751 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4811 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),Z6088,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2318,(R Z6915 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7559 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5050 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1376,(R Z6228 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2534 113),(R (R Z7090 u10 10) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,Z7754,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5266 u20 20) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6608,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7186 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u79 Z746 79),Z5828,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6740 u10 10),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z3057 127),(R Z7283 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4210 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4892 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R Z6126 u10 10),Z1167,Z1167⟩,⟨(R u42 Z2360 42),Z6970,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3265 63),Z7595,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z328 79),Z5101,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1410 26),Z6334,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2569 113),(R (R Z7111 u10 10) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,(R Z7831 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),Z5439,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),(R Z6639 u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2826 63),(R (R Z7210 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3816⟩,⟨⟨(R u15 Z765 15),(R (R Z5860 u56 56) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,(R Z6794 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3127 63),Z7360,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨Z146,(R (R Z4919 u76 76) u124 124),Z146,Z146⟩,⟨Z1261,(R Z6159 u10 10),Z1261,Z1261⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z7638,Z3327,Z3327⟩⟩,⟨⟨Z372,(R Z5184 u56 56),Z372,Z372⟩,⟨Z1494,Z6432,Z1494,Z1494⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z7133 u10 10),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3632⟩,⟨⟨Z695,(R Z5605 u56 56),Z695,Z695⟩,⟨(R u100 (R u99 Z1852 99) 100),Z6672,(R u100 (R u99 Z1852 99) 100),(R u100 (R u99 Z1852 99) 100)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7233 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5990,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2139 42),Z6836,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3196,(R Z7461 u104 104),Z3196,Z3196⟩,(R Z4726 u56 56)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4980 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),(R Z6194 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2502 u104 104),(R (R Z7052 u10 10) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3433,Z7692,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z447 65),(R Z5221 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1528 86),Z6547,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2706 49),(R Z7163 u10 10),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3696⟩,⟨⟨Z719,Z5726,Z719,Z719⟩,⟨(R u102 Z1905 102),Z6700,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u42 Z2977 42),(R Z7254 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4110 u56 56) u76 76)⟩,⟨⟨Z969,(R Z6032 u10 10),Z969,Z969⟩,⟨Z2238,(R Z6890 u10 10),Z2238,Z2238⟩,⟨Z3220,(R Z7510 u88 88),Z3220,Z3220⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4836 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1110 86),Z6099,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2342,(R Z6946 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z7567,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5055 u56 56) u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1390,Z6242,Z1390,Z1390⟩,⟨Z2541,(R Z7096 u10 10),Z2541,Z2541⟩,⟨Z3498,Z7760,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z556 79),(R Z5299 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1627,Z6614,Z1627,Z1627⟩,⟨(R u102 Z2787 102),(R Z7191 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3764⟩,⟨⟨(R u79 Z750 79),(R Z5832 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,(R Z6745 u10 10),Z2001,Z2001⟩,⟨Z3079,(R Z7287 u82 82),Z3079,Z3079⟩,(R (R Z4241 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4898 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),(R Z6139 u10 10),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2372 u38 38),(R Z6985 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3271 63),(R Z7612 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5135 u56 56),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6362 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2575 113),(R Z7117 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,Z7839,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z647 79),(R Z5451 u56 56),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R Z6648 u104 104),Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3858⟩,⟨⟨(R u79 Z786 79),Z5865,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2109,(R Z6802 u88 88),Z2109,Z2109⟩,⟨(R u127 Z3152 127),(R Z7398 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4538⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4926 u20 20) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1280,(R Z6164 u10 10),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7039 u10 10) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩,⟨⟨Z390,Z5189,Z390,Z390⟩,⟨Z1499,Z6470,Z1499,Z1499⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R Z7145 u10 10) u104 104),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,Z3641⟩,⟨⟨Z703,(R Z5640 u56 56),Z703,Z703⟩,⟨(R u100 Z1859 100),Z6680,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2932 49),(R Z7240 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩,⟨⟨Z936,(R Z6004 u104 104),Z936,Z936⟩,⟨(R u42 Z2147 42),Z6843,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3200,(R Z7490 u88 88),Z3200,Z3200⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5008 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z6204 u82 82),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u49 Z2509 49),(R Z7062 u10 10),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7713 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z455,(R (R Z5244 u20 20) u56 56),Z455,Z455⟩,⟨(R u86 Z1535 86),Z6555,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2731 113),(R Z7168 u10 10),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3716⟩,⟨⟨(R u15 Z726 15),(R Z5740 u56 56),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1956 102),(R Z6713 u10 10),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7267 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,Z4138⟩,⟨⟨Z1016,Z6040,Z1016,Z1016⟩,⟨(R u42 Z2246 42),(R Z6897 u10 10),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3224,(R Z7517 u88 88),Z3224,Z3224⟩,(R Z4769 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4847 u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6106 u10 10),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2347,(R Z6954 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z7578,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z5069 u20 20),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1395 26),(R Z6268 u104 104),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2545 49),(R Z7102 u10 10),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,Z7766,Z3536,Z3536⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z5304 u20 20) u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1644,Z6623,Z1644,Z1644⟩,⟨(R u86 Z2792 86),(R Z7198 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3793⟩,⟨⟨(R u79 Z757 79),(R Z5836 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u99 Z2016 99),(R Z6751 u82 82),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3088,(R Z7292 u82 82),Z3088,Z3088⟩,(R (R Z4246 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4902 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R Z6146 u10 10),Z1190,Z1190⟩,⟨(R u102 Z2382 102),(R Z6994 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3294 127),Z7624,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z353,Z5147,Z353,Z353⟩,⟨Z1447,(R Z6372 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R Z7123 u10 10),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,Z7847,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z658 79),(R Z5496 u56 56),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6655,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R u127 Z2850 127),(R Z7222 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3864⟩,⟨⟨(R u79 Z793 79),(R Z5870 u56 56),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2128,(R Z6811 u104 104),Z2128,Z2128⟩,⟨(R u127 Z3163 127),Z7413,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4634⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z4934 u20 20) u56 56) u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1286 u90 90),(R Z6170 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2465,(R (R Z7043 u10 10) u82 82),Z2465,Z2465⟩,⟨Z3375,Z7662,Z3375,Z3375⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5209 u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1504,Z6512,Z1504,Z1504⟩,⟨(R u100 Z2679 100),(R (R Z7154 u10 10) u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3680⟩,⟨⟨Z710,(R Z5651 u56 56),Z710,Z710⟩,⟨Z1871,Z6687,Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7245 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4034⟩,⟨⟨Z948,Z6012,Z948,Z948⟩,⟨(R u42 (R Z2159 u10 10) 42),Z6869,(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨Z3208,(R Z7499 u88 88),Z3208,Z3208⟩,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5032 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1350,(R Z6211 u82 82),Z1350,Z1350⟩,⟨(R u49 Z2524 49),(R Z7072 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7724,Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z5254 u20 20),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1546 86),Z6559,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2739 113),(R Z7172 u10 10),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R u15 Z734 15),(R Z5748 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1960 102),Z6721,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7274 u82 82) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4170⟩,⟨⟨(R Z1021 u88 88),Z6062,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2254 42),(R (R Z6903 u82 82) u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3228,(R Z7529 u88 88),Z3228,Z3228⟩,(R Z4778 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23783 ok23783)
