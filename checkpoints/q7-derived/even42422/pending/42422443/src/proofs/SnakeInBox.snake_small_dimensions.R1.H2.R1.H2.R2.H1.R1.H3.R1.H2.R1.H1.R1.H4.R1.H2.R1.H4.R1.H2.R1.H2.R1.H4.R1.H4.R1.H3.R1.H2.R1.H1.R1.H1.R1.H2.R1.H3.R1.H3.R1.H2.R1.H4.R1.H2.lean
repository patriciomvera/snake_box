import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s23777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598438966) (lf 57349) (lf 57349)) (node (lf 31339370061863) (lf 9298086860234290741312) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071970524325265550) (lf 6789068428839538032652) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980598973) (lf 7231970454783723536440) (lf 16980598973) (lf 16980598973))) (node (node (lf 2885902347) (lf 927820693310439440) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 765688908842614796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16846119123) (lf 9002956940865608237068) (lf 16846119123) (lf 16846119123)) (lf 3473693)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 945849386612178986) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 9002956945263654748180) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 778273) (lf 117661971955796) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 7674476113383164837896) (lf 1597507) (lf 1597507)) (node (lf 9224480056519836713138) (lf 9002947947960004640806) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870333050617872))) (node (node (node (lf 1597579) (lf 113260637323342) (lf 1597579) (lf 1597579)) (node (lf 12416524425) (lf 963883577471844430) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020455122562727954) (lf 7674584201973245181964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 909407) (lf 8707809059874974351416) (lf 909407) (lf 909407))) (node (node (lf 702640716170477700) (lf 9150539902853831098384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 1098955282677751820) (lf 64325255864341) (lf 64325255864341)) (node (lf 2105553) (lf 7453232284685629177876) (lf 2105553) (lf 2105553)) (lf 3260711)) (node (node (lf 116558232961156) (lf 9150512894450206359592) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 936846585403932722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906726091) (lf 1098968476816900132) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 270365) (lf 864786790262145070) (lf 270365) (lf 270365)) (node (lf 12027736550504384708614) (lf 6789140484234552836104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135043461982863588) (lf 846777889042399280) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 981891931620196380))) (node (node (node (lf 11074084997) (lf 1135026965952036954) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 9298140915524447191126) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 7305712370893166362636) (lf 64327135158293) (lf 64327135158293)) (node (lf 8658034801) (lf 9003074060844199149628) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222795) (lf 117658213859356) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 945837291984273428) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925351) (lf 7453286327881157722132) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 466953) (lf 12482723892) (lf 466953) (lf 466953)) (node (lf 11658900734477227950108) (lf 909834883244310596) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16913375460) (lf 7453331372673524531236) (lf 16913375460) (lf 16913375460)) (lf 3195253)) (node (node (lf 1351843) (lf 954863182198259764) (lf 1351843) (lf 1351843)) (node (lf 114362498449544) (lf 1062924286098276360) (lf 114362498449544) (lf 114362498449544)) (node (lf 16577650871) (lf 1062958370958917680) (lf 16577650871) (lf 16577650871)) (lf 13087801408))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 62125695639569) (lf 828737104602660872) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 8707709956493916209164) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 8707773038774536716358) (lf 3227913) (lf 3227913))) (node (node (lf 114908697059469) (lf 7822284264148849655836) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 1098983323445657636) (lf 3825655849) (lf 3825655849)) (node (lf 6778560549) (lf 7674692292762348781588) (lf 6778560549) (lf 6778560549)) (lf 3195205)) (node (node (lf 10477894764999764770828) (lf 116560715481146) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564859) (lf 1098989367538212938) (lf 1564859) (lf 1564859)) (node (lf 13577380161132323012656) (lf 846767993437683750) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3359103)) (node (node (lf 88859811120685952419553314) (lf 116555749425204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529741) (lf 7674692286165279014920) (lf 7315529741) (lf 7315529741)) (node (lf 16980599003) (lf 7674692309255023198258) (lf 16980599003) (lf 16980599003)) (lf 927848737299611694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320695902262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 9298113881832055013440) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 7453151215494289850380) (lf 62127843434513) (lf 62127843434513)) (node (lf 17249050813) (lf 7453367412465659838520) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476770955) (lf 7084387473004291375120) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 828739303625916428) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794261) (lf 6789140490831622602772) (lf 1794261) (lf 1794261)) (lf 3408159)) (node (node (lf 14161240211) (lf 116559507521576) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 105015708942384) (lf 1531963) (lf 1531963)) (node (lf 16711999657) (lf 6936723459416915230756) (lf 16711999657) (lf 16711999657)) (lf 3539279)) (node (node (lf 86441664369572614215221262) (lf 138552693194836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 666607514862911496) (lf 680003) (lf 680003)) (node (lf 66528305913909) (lf 9002812842170206535722) (lf 66528305913909) (lf 66528305913909)) (lf 1116999919636250640))) (node (node (node (lf 1089541) (lf 1135020368882270286) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 9150566958536455831630) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 6936723446222775697420) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105583) (lf 7453367414664683094076) (lf 2105583) (lf 2105583))) (node (node (lf 85771370446980) (lf 9150548910053085855760) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987297813) (lf 105013292957716) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 801722100888240148) (lf 843877) (lf 843877)) (lf 3195179)) (node (node (lf 450583) (lf 8043744278822639026216) (lf 450583) (lf 450583)) (node (lf 1548349) (lf 882806688410271800) (lf 1548349) (lf 1548349)) (node (lf 16846250187) (lf 7305712384087305895972) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 532513) (lf 7822284274044454305838) (lf 532513) (lf 532513)) (node (lf 15503909063) (lf 8707601867903835865096) (lf 15503909063) (lf 15503909063)) (node (lf 1135043461982748884) (lf 936849882931986480) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 11275624488))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 9298276025712291807322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 7231952416195958210572) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105597) (lf 9002902928456405270596) (lf 2105597) (lf 2105597))) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 860278799299035172) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 6107144219) (lf 14630469684) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 945863680263340100) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449731119) (lf 7453367401470543560740) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 1351717) (lf 102262098051124) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 7674647250169005228040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130805) (lf 1098989367538040880) (lf 16712130805) (lf 16712130805)) (lf 14228676692))) (node (node (node (lf 1140924421) (lf 116557896908816) (lf 1140924421) (lf 1140924421)) (node (lf 32439284441139) (lf 909801897895477256) (lf 32439284441139) (lf 32439284441139)) (node (lf 135254360342678) (lf 7748515293456293724172) (lf 135254360342678) (lf 135254360342678)) (node (lf 3375377) (lf 9003074068540780544074) (lf 3375377) (lf 3375377))) (node (node (lf 720655664502898824) (lf 9298023790048298139676) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825639465) (lf 860288695038050342) (lf 3825639465) (lf 3825639465)) (node (lf 1876133) (lf 7305793440084505690132) (lf 1876133) (lf 1876133)) (lf 3162439)) (node (node (lf 10478020867438799912972) (lf 113262583201856) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 35738222010417) (lf 1062964968028889170) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986896947) (lf 1062940778772693030) (lf 7986896947) (lf 7986896947)) (lf 3473791)) (node (node (lf 96218610196615) (lf 7822284278442500816950) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 7453367386077380771848) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250203) (lf 7674728338052042227762) (lf 16846250203) (lf 16846250203)) (lf 1116999921649516590)))) (node (node (node (node (lf 1335429) (lf 963872585778118714) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 9150566950839874437184) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 9002677717688710758412) (lf 14027448465) (lf 14027448465)) (node (lf 9445872513900345131196) (lf 9002893914660080746552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476885643) (lf 9150449830861283524624) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 891789698409218060) (lf 29140480991253) (lf 29140480991253)) (node (lf 2072789) (lf 7453223277486374420500) (lf 2072789) (lf 2072789)) (lf 3178789)) (node (node (lf 5704491029) (lf 136350717116456) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648939) (lf 107758515421232) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876137) (lf 7674611236765148987428) (lf 1876137) (lf 1876137)) (lf 3227987)) (node (node (lf 1564833) (lf 14630649946) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 7231790284410349322248) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 7748542331546732412970) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107212853116956))) (node (node (node (lf 4630585349) (lf 1117009268907638868) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 9298276019115222040654) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 882782497342357516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056383) (lf 9002893916859104002108) (lf 2056383) (lf 2056383))) (node (node (lf 5301739535) (lf 92369446043676) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508531) (lf 860290892853379092) (lf 65424767508531) (lf 65424767508531)) (node (lf 942183) (lf 909808493555744788) (lf 942183) (lf 942183)) (lf 3244337)) (node (node (lf 14429642899) (lf 105564793733166) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1062950674377728056) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584194661) (lf 9002812838871671652388) (lf 7584194661) (lf 7584194661)) (lf 3285391)) (node (node (lf 1319069) (lf 8043708253324154880046) (lf 1319069) (lf 1319069)) (node (lf 1630405) (lf 6936723444023752441864) (lf 1630405) (lf 1630405)) (node (lf 16712130803) (lf 936852081955274800) (lf 16712130803) (lf 16712130803)) (lf 1135014319756378152))) (node (node (node (lf 1105927) (lf 7600761199080276983824) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 860268901815189512) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319301) (lf 7748461250260765179916) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105537) (lf 9002920942854914785348) (lf 2105537) (lf 2105537))) (node (node (lf 26939175837705) (lf 954848888547082268) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 860288694903832612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 7453313349478921994260) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 12550643867) (lf 105565330604086) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 1098986069003329604) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911023) (lf 7748542328248197529636) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 963875879145439284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436432453) (lf 7231952413996934955016) (lf 5436432453) (lf 5436432453)) (node (lf 16712114361) (lf 1062964968028782640) (lf 16712114361) (lf 16712114361)) (lf 14631329882))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 1098983321566609416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 991319) (lf 8707754992490189996044) (lf 991319) (lf 991319)) (lf 3277077)) (node (node (lf 936836693155217544) (lf 927827292662120476) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120705081) (lf 1098983323579875366) (lf 8120705081) (lf 8120705081)) (node (lf 16443547845) (lf 8707745989688981749780) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 12684861595) (lf 12885819456) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268019740704) (lf 5460866824533992112136) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846332147) (lf 9002812839971183280166) (lf 16846332147) (lf 16846332147)) (lf 13087408144)) (node (node (lf 8486322024707362447522) (lf 7822284280641524072506) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858300615) (lf 9002893888271801679880) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727732019261) (lf 7453376416366379712562) (lf 68727732019261) (lf 68727732019261)) (lf 117660831105076)))) (node (node (node (node (lf 1335431) (lf 1116999922857476160) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 954876378217087054) (lf 11342766217) (lf 11342766217)) (node (lf 50033618231379) (lf 6936714439023520940044) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056863) (lf 8707773031077955321912) (lf 1056863) (lf 1056863))) (node (node (lf 1946296333) (lf 9150512881256066826256) (lf 1946296333) (lf 1946296333)) (node (lf 33538930286613) (lf 945860934504169484) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553096568988) (lf 9002749779680795328532) (lf 138553096568988) (lf 138553096568988)) (lf 3309861)) (node (node (lf 117108525670533) (lf 864783491727261736) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393259) (lf 134148203995184) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315742763) (lf 882795691481890852) (lf 7315742763) (lf 7315742763)) (lf 3178841)) (node (node (lf 1237135) (lf 16912449648) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 9002677715489687502856) (lf 1630279) (lf 1630279)) (node (lf 139104933028053) (lf 891810587452260400) (lf 139104933028053) (lf 139104933028053)) (lf 954852741669879836))) (node (node (node (lf 4630683653) (lf 117660831318102) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9298122900026426048596) (lf 1433647) (lf 1433647)) (node (lf 7852433491) (lf 1098955282677366796) (lf 7852433491) (lf 7852433491)) (node (lf 1153058960071049406) (lf 8707773033276978577468) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 9731956875) (lf 102265050841116) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 891794096455729172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 6789203541226405904404) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 963870385950048390) (lf 11677859886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311925) (lf 936852082962071612) (lf 68723839311925) (lf 68723839311925)) (node (lf 138554371817700) (lf 7674674287159932289060) (lf 138554371817700) (lf 138554371817700)) (lf 3482023)) (node (node (lf 303139) (lf 963865985285799982) (lf 303139) (lf 303139)) (node (lf 1712325) (lf 828737101985349640) (lf 1712325) (lf 1712325)) (node (lf 16577880279) (lf 936856480001851440) (lf 16577880279) (lf 16577880279)) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 7600815242275805528080) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 747672311309844488) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 7305757406889440149516) (lf 14295802005) (lf 14295802005)) (node (lf 3285391) (lf 8707809066472044118084) (lf 3285391) (lf 3285391))) (node (node (lf 82209907356971112272592904) (lf 7084387479601361141788) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772813353) (lf 909817291058266148) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693637) (lf 9002839851673342902292) (lf 7315693637) (lf 7315693637)) (lf 3506497)) (node (node (lf 1286173) (lf 12214730806) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1098987168514957382) (lf 516155) (lf 516155)) (node (lf 13577380161132323242064) (lf 9002956954059747770404) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3391869)) (node (node (lf 1368103) (lf 954876376337989684) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 9002839845076273135624) (lf 5033730061) (lf 5033730061)) (node (lf 8389615675) (lf 7453313365971596410930) (lf 8389615675) (lf 8389615675)) (lf 16644595832))) (node (node (node (lf 756683911430455428) (lf 7822203192758487072784) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837769598262853778) (lf 860277698176778252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765570287405265141786) (lf 9002920912068589207564) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424537)) (node (node (lf 5570453523) (lf 9150539909450900865052) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297257) (lf 860288695306485802) (lf 136901614297257) (lf 136901614297257)) (node (lf 1958119) (lf 8707773011286746021908) (lf 1958119) (lf 1958119)) (lf 3260747)) (node (node (lf 12684861589) (lf 117661569302606) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151800) (lf 6789032397843495747592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577880243) (lf 7674728331454972461094) (lf 16577880243) (lf 16577880243)) (lf 864780748316999696)) (node (node (lf 1384489) (lf 7822347334334842257472) (lf 1384489) (lf 1384489)) (node (lf 1071971074416656582) (lf 9003074032256896827400) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 14020102025499227553852) (lf 9002920932959310135346) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 927841589735833654))))) (node (node (node (node (node (lf 155653) (lf 1116992774085738550) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 7896161332227578953792) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 6936642381429482881036) (lf 1712209) (lf 1712209)) (node (lf 17249050869) (lf 8707709980683172020280) (lf 17249050869) (lf 17249050869))) (node (node (lf 5033517067) (lf 954842291477315600) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286643) (lf 105012756086796) (lf 33538930286643) (lf 33538930286643)) (node (lf 16846119115) (lf 9003074034455920082956) (lf 16846119115) (lf 16846119115)) (lf 3490077)) (node (node (lf 12013723795) (lf 102265856147496) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 1062942977796333610) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781927) (lf 9003074038853966594068) (lf 16577781927) (lf 16577781927)) (lf 3440975)) (node (node (lf 221207) (lf 119860995244116) (lf 221207) (lf 221207)) (node (lf 565315) (lf 8707493781512778776584) (lf 565315) (lf 565315)) (node (lf 2007157) (lf 9003074048749571244070) (lf 2007157) (lf 2007157)) (lf 963877532305375248))) (node (node (node (lf 1335443) (lf 113262784806990) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 9150548944137946316878) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438020456222074355730) (lf 7748371178268217606156) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 115457138689183988937637950) (lf 9002956965054864048184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 702640716170477700) (lf 9298113855443775946768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 860277698713649172) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712289) (lf 9002758786880050085908) (lf 1712289) (lf 1712289)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 9298086847040151207976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029082) (lf 1098983324385181746) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906726059) (lf 6789203550022498926628) (lf 15906726059) (lf 15906726059)) (lf 3473755)) (node (node (lf 2214830097) (lf 954858784151732270) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 6936714436824497684488) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135043461982863572) (lf 882806686598234160) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 107212853608476))) (node (node (node (lf 13221568645) (lf 136350381572208) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1117010363386036310) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 7748434228663000907788) (lf 7852433477) (lf 7852433477)) (node (lf 8658034753) (lf 7453376426261984362564) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892706443) (lf 119857237147676) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1062930883168428052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990887) (lf 7674647256766074994708) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 10330428900450144256008) (lf 12885426228) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 106115557187741) (lf 936856487451033668) (lf 106115557187741) (lf 106115557187741)) (node (lf 1957999) (lf 7674692301558441803812) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 1368227) (lf 1116992771199516724) (lf 1368227) (lf 1368227)) (node (lf 6107553867) (lf 1098953083654111240) (lf 6107553867) (lf 6107553867)) (node (lf 2039929) (lf 936859778536783920) (lf 2039929) (lf 2039929)) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446929) (lf 882810539452432392) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151175) (lf 7305793435686459179020) (lf 5839151175) (lf 5839151175)) (node (lf 3293449) (lf 9003074066341757288518) (lf 3293449) (lf 3293449))) (node (node (lf 88520417976457) (lf 7896071240443822080028) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 1098968476817285156) (lf 8120639543) (lf 8120639543)) (node (lf 1941733) (lf 7748479269057321205780) (lf 1941733) (lf 1941733)) (lf 3260741)) (node (node (lf 10478020867438799962132) (lf 12483166266) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564855) (lf 945870277333106768) (lf 1564855) (lf 1564855)) (node (lf 13577380161132188794928) (lf 882796790993518630) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 1135023662652096564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315431437) (lf 7748479262460251439112) (lf 7315431437) (lf 7315431437)) (node (lf 16980598971) (lf 9002857882564526833714) (lf 16980598971) (lf 16980598971)) (lf 954870335063883822)))) (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 8043744292016778559552) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965201) (lf 7674512144379207122956) (lf 7583965201) (lf 7583965201)) (node (lf 16980549869) (lf 7674728341350577111096) (lf 16980549869) (lf 16980549869))) (node (node (lf 13624254603) (lf 7822284257551779889168) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 846753702135431180) (lf 33538661834789) (lf 33538661834789)) (node (lf 2072795) (lf 6936714443421567451156) (lf 2072795) (lf 2072795)) (lf 3440927)) (node (node (lf 14161436819) (lf 117659019165736) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 101161445556272) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892521) (lf 7231871364596804927524) (lf 1892521) (lf 1892521)) (lf 3211601)) (node (node (lf 1319067) (lf 119861129461846) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 6567707497755597504520) (lf 1614019) (lf 1614019)) (node (lf 68727329169461) (lf 6936804527508742930474) (lf 68727329169461) (lf 68727329169461)) (lf 878294296783290396))) (node (node (node (lf 872488965) (lf 963886881576763476) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 9298140911126400680014) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056162730178) (lf 801717702841729036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105535) (lf 7674728343549600366652) (lf 2105535) (lf 2105535))) (node (node (lf 85771571798148) (lf 9298122862643030704144) (lf 85771571798148) (lf 85771571798148)) (node (lf 93091568025198314593337364) (lf 860285395295158292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 876645) (lf 828743699055116308) (lf 876645) (lf 876645)) (lf 3309867)) (node (node (lf 712727) (lf 11677368366) (lf 712727) (lf 712727)) (node (lf 35738222026805) (lf 891817741928415288) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250155) (lf 7674647265562168016932) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 4362346513) (lf 7896071250339426730030) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 9002749773083725561864) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023543) (lf 1062950674377408560) (lf 2023543) (lf 2023543)) (lf 13087604776))) (node (node (node (lf 11074183301) (lf 702640710196887568) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 105014367084580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916741) (lf 7305739392490930634764) (lf 14295916741) (lf 14295916741)) (node (lf 17249050817) (lf 7674755369545411149892) (lf 17249050817) (lf 17249050817))) (node (node (lf 1187857) (lf 783712100559470620) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 860280998322323492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 6936804515414115024916) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 6107389979) (lf 917556) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 1062957277017636932) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040943823) (lf 7674728330355460833316) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 10773132748219717271556) (lf 1135009369000722484) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 981897982089117834) (lf 8707664918298619166728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905775554745) (lf 945870276460675120) (lf 136905775554745) (lf 136905775554745)) (lf 14362632278))) (node (node (node (lf 2751602697) (lf 117657408552976) (lf 2751602697) (lf 2751602697)) (node (lf 32439284424723) (lf 936823495659749384) (lf 32439284424723) (lf 32439284424723)) (node (lf 135254360244374) (lf 8707745985290935238668) (lf 135254360244374) (lf 135254360244374)) (node (lf 3408145) (lf 9002956978249003581520) (lf 3408145) (lf 3408145))) (node (node (lf 936828446616682632) (lf 7822347314543632957468) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120639541) (lf 882810541465698342) (lf 8120639541) (lf 8120639541)) (node (lf 16443613413) (lf 7453367392674450538516) (lf 16443613413) (lf 16443613413)) (lf 3211591)) (node (node (lf 103914386186389) (lf 116561118134336) (lf 103914386186389) (lf 103914386186389)) (node (lf 96716463925156082222497824) (lf 1098993770618060882) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255332403) (lf 1098969576328527910) (lf 8255332403) (lf 8255332403)) (lf 3506559)) (node (node (lf 100617059360903) (lf 8043645207327418089526) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465414) (lf 7674728314962298044424) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250171) (lf 7748515314347014651954) (lf 16846250171) (lf 16846250171)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597573) (lf 927847087293972544) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1116998268758130752) (lf 11342766245) (lf 11342766245)) (node (lf 14027448465) (lf 738667307924226060) (lf 14027448465) (lf 14027448465)) (node (lf 1056891) (lf 7674737348549831868472) (lf 1056891) (lf 1056891))) (node (node (lf 13624369291) (lf 7822347307946563190800) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 909804095509356556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745053) (lf 7674584206371291693076) (lf 1745053) (lf 1745053)) (lf 3195173)) (node (node (lf 5704687637) (lf 138549740404776) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648923) (lf 111063492804656) (lf 103916399648923) (lf 103916399648923)) (node (lf 2039977) (lf 801730896981262372) (lf 2039977) (lf 2039977)) (lf 3277139)) (node (node (lf 1269911) (lf 136354072559706) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (node (lf 139104933028083) (lf 828760191729549360) (lf 139104933028083) (lf 139104933028083)) (lf 878301993364799516))) (node (node (node (lf 2483134469) (lf 1135023667417153620) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 8043744303011894837332) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 909804095509233676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023663) (lf 7453376421863937851452) (lf 2023663) (lf 2023663))) (node (node (lf 5301723147) (lf 95667980976156) (lf 5301723147) (lf 5301723147)) (node (lf 30239992635415) (lf 882810540257738772) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 936830091722620948) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 12282159239) (lf 113261375242286) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 882810542942093372) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389533805) (lf 6936804524210208047140) (lf 8389533805) (lf 8389533805)) (lf 3375473)) (node (node (lf 12953329809) (lf 9150512897748741242926) (lf 12953329809) (lf 12953329809)) (node (lf 1712327) (lf 7231871349203642138632) (lf 1712327) (lf 1712327)) (node (lf 16712130791) (lf 1062952873400696880) (lf 16712130791) (lf 16712130791)) (lf 11678277678))) (node (node (node (lf 2617319431) (lf 7822122127965194256400) (lf 2617319431) (lf 2617319431)) (node (lf 26941189333009) (lf 666607518017028104) (lf 26941189333009) (lf 26941189333009)) (node (lf 117112149942421) (lf 8707691942095406694412) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 7748569367438147846212) (lf 3162371) (lf 3162371))) (node (node (lf 44531361882121) (lf 963856087936040988) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 860290893927120932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 7674674278363839266836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 12550627467) (lf 113261912113206) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550108) (lf 909835982755938374) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040714415) (lf 8707773020082839044132) (lf 16040714415) (lf 16040714415)) (lf 3187075)) (node (node (lf 125355601207458) (lf 105560632983604) (lf 125355601207458) (lf 125355601207458)) (node (lf 7315529803) (lf 7453313342881852227592) (lf 7315529803) (lf 7315529803)) (node (lf 17249018041) (lf 1099008059235991600) (lf 17249018041) (lf 17249018041)) (lf 1335408))) (node (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031319405306755432466) (lf 1098953083654496264) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 991317) (lf 7674755338759085572108) (lf 991317) (lf 991317)) (lf 3293461)) (node (node (lf 1204243) (lf 9150512887853136592924) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1098969576328912934) (lf 8120639529) (lf 8120639529)) (node (lf 16443547813) (lf 9002893894868871446548) (lf 16443547813) (lf 16443547813)) (lf 3342663)) (node (node (lf 10805813389) (lf 136352327729216) (lf 10805813389) (lf 10805813389)) (node (lf 106115557171361) (lf 6051162634893771505672) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443662547) (lf 6936804525309719674918) (lf 16443662547) (lf 16443662547)) (lf 878297594512916496)) (node (node (lf 8486285992611741450374) (lf 864793390553235514) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967755) (lf 8707773004689676255240) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727329366077) (lf 9002902918560800620594) (lf 68727329366077) (lf 68727329366077)) (lf 119859854393396)))) (node (node (node (node (lf 1597575) (lf 954876381639639118) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 9150539936938691559502) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438020456222141603906) (lf 7231862344203410636812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1007735) (lf 7748569360841078079544) (lf 1007735) (lf 1007735))) (node (node (lf 9887580933094851559428) (lf 9298086833846011674640) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 945832893937762316) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 747678905225494548) (lf 778331) (lf 778331)) (lf 3326245)) (node (node (lf 85771907383428) (lf 7822284270745919422504) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 860288695843356722) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181262891) (lf 891802890870849572) (lf 7181262891) (lf 7181262891)) (lf 3211609)) (node (node (lf 1564823) (lf 138555109113976) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 6125057697579801018376) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905641205973) (lf 936846584397054000) (lf 136905641205973) (lf 136905641205973)) (lf 954870333855924252))) (node (node (node (lf 4630814725) (lf 1135024766928781398) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 1135023662652325972) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933397) (lf 6789203536828359393292) (lf 5704933397) (lf 5704933397)) (node (lf 8658067577) (lf 8707800054874742849596) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956871) (lf 105563585773596) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 909808494965243924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 6936777493816350752788) (lf 1990885) (lf 1990885)) (lf 3424565)) (node (node (lf 3825377289) (lf 136351119769646) (lf 3825377289) (lf 3825377289)) (node (lf 68723839311901) (lf 1098981670956818492) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906717924) (lf 8707691955289546227748) (lf 15906717924) (lf 15906717924)) (lf 3506545)) (node (node (lf 319523) (lf 1116988373153480750) (lf 319523) (lf 319523)) (node (lf 14027366537) (lf 846751500763267080) (lf 14027366537) (lf 14027366537)) (node (lf 16577880247) (lf 1062957271447273520) (lf 16577880247) (lf 16577880247)) (lf 13087719478))) (node (node (node (lf 10134560903) (lf 7822176171160722800656) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 105012487651336) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416725) (lf 7453331359479384997900) (lf 16443416725) (lf 16443416725)) (node (lf 3326211) (lf 9002956971651933814852) (lf 3326211) (lf 3326211))) (node (node (lf 82209907429036952849072140) (lf 7822257242551085383708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 936838888822538276) (lf 3825655861) (lf 3825655861)) (node (lf 7315693605) (lf 7231970434992514236436) (lf 7315693605) (lf 7315693605)) (lf 3522881)) (node (node (lf 33537319477269) (lf 136351656640566) (lf 33537319477269) (lf 33537319477269)) (node (lf 516151) (lf 936859779543466058) (lf 516151) (lf 516151)) (node (lf 13577380161132323242032) (lf 9003074047650059616292) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3416479)) (node (node (lf 30239724216359) (lf 981897974504865844) (lf 30239724216359) (lf 30239724216359)) (node (lf 7315480589) (lf 7231970428395444469768) (lf 7315480589) (lf 7315480589)) (node (lf 8255135803) (lf 8707691962986127622194) (lf 8255135803) (lf 8255135803)) (lf 16912769148))) (node (node (node (lf 1138699) (lf 7895990169053459496976) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 738667311078342668) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12765696389844703002650) (lf 8707800028486463782924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375389)) (node (node (lf 10134659219) (lf 8043744272225569259548) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184553) (lf 882810541734133802) (lf 136902151184553) (lf 136902151184553)) (node (lf 2023655) (lf 9002920916466635718676) (lf 2023655) (lf 2023655)) (lf 3342667)) (node (node (lf 12684861581) (lf 13825343566) (lf 12684861581) (lf 12684861581)) (node (lf 9445602264933595545760) (lf 6936606350433440595976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846315731) (lf 9002893904764476096550) (lf 16846315731) (lf 16846315731)) (lf 927831143100301328)) (node (node (lf 26940786663461) (lf 7896134310629814681664) (lf 26940786663461) (lf 26940786663461)) (node (lf 936862535504150670) (lf 6051198665889813790732) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 14020102025498824900668) (lf 9002947954557074407474) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 954863187500105782))))) (node (node (node (node (node (lf 286725) (lf 1116999922186387510) (lf 286725) (lf 286725)) (node (lf 31338833174537) (lf 954868681635692608) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965263) (lf 7231790286609372577804) (lf 7583965263) (lf 7583965263)) (node (lf 141304224719037) (lf 9002857885863061717048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9597722763) (lf 79172353818640) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 860285394758287372) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698504347) (lf 738671705970737172) (lf 14698504347) (lf 14698504347)) (lf 3522845)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (node (lf 1116998273120780456) (lf 1098971775352168490) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15503777959) (lf 747687701318516772) (lf 15503777959) (lf 15503777959)) (lf 3457359)) (node (node (lf 221199) (lf 14227996756) (lf 221199) (lf 221199)) (node (lf 581699) (lf 9002641686692668473352) (lf 581699) (lf 581699)) (node (lf 68727597867093) (lf 6936777505910978658346) (lf 68727597867093) (lf 68727597867093)) (lf 981891930814890000))) (node (node (node (lf 1597587) (lf 1117005970372755534) (lf 1597587) (lf 1597587)) (node (lf 32438747488267) (lf 9298122896727891165262) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953392339) (lf 8707601870102859120652) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105595) (lf 9003074058645175894072) (lf 2105595) (lf 2105595))) (node (node (lf 79174300680324) (lf 8043744265628499492880) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299813) (lf 860278798225293332) (lf 64325524299813) (lf 64325524299813)) (node (lf 2105505) (lf 6789167512429386874900) (lf 2105505) (lf 2105505)) (lf 3424553)) (node (node (lf 116558702747780) (lf 7896161319033439420456) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150619963546) (lf 860290895269298232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943819) (lf 6936777502612443775012) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 4362346525) (lf 95665028235310) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 7231862342004387381256) (lf 14430101703) (lf 14430101703)) (node (lf 1117027414004498644) (lf 891813885987192880) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1116999920441557020))) (node (node (node (lf 10000375941) (lf 136352529055856) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1135024762163953750) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 8707664920497642422284) (lf 5704818709) (lf 5704818709)) (node (lf 8657969217) (lf 7674737355146901635140) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 10469900316) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 1098983322371915796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 7748434233061047418900) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 1269787) (lf 13825065012) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 936856481008582724) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584211023) (lf 8707709969688055742500) (lf 7584211023) (lf 7584211023)) (lf 3309941)) (node (node (lf 1400995) (lf 864793387331960884) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 6789203534629336137736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131065) (lf 945866977925742640) (lf 8121131065) (lf 8121131065)) (lf 13826023502))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681310224) (lf 882780300131205128) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254360342726) (lf 7453367388276404027404) (lf 135254360342726) (lf 135254360342726)) (node (lf 3326217) (lf 8707800062571324244042) (lf 3326217) (lf 3326217))) (node (node (lf 114908697043081) (lf 864776897878818844) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543157) (lf 105014500917286) (lf 4362543157) (lf 4362543157)) (node (lf 2007269) (lf 8707709960891962720276) (lf 2007269) (lf 2007269)) (lf 3293509)) (node (node (lf 10478020867438799962124) (lf 136351925076026) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564847) (lf 1062963868517261392) (lf 1564847) (lf 1564847)) (node (lf 7852679251) (lf 891803990382477350) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 88859811120682653817520134) (lf 981902372551442484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495239061718728716) (lf 8707709954294892953608) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16846315739) (lf 7305793456577180106802) (lf 16846315739) (lf 16846315739)) (lf 963877534318641198)))) (node (node (node (node (lf 1138821) (lf 927843788759089210) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 963875880890449984) (lf 31339370061833) (lf 31339370061833)) (node (lf 1513271052884099088) (lf 7748299120674179547148) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549821) (lf 7748515317645549535288) (lf 16980549821) (lf 16980549821))) (node (node (lf 11476787339) (lf 7896071233846752313360) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 882810539720867852) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794205) (lf 7231862348601457147924) (lf 1794205) (lf 1794205)) (lf 3490079)) (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (node (lf 67624059232307) (lf 105015977410608) (lf 67624059232307) (lf 67624059232307)) (node (lf 2040037) (lf 7674593222366639472676) (lf 2040037) (lf 2040037)) (lf 3162451)) (node (node (lf 1319063) (lf 14362214486) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 6789068426640514777096) (lf 1630403) (lf 1630403)) (node (lf 112434676557187077582389332) (lf 9002857878166480322602) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 10940022812))) (node (node (node (lf 1409359877) (lf 981901280086278228) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 1117005965339525198) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 828739301008605196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 7748515319844572790844) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 981863891120898064) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 860288693830090772) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 846758097833033748) (lf 942181) (lf 942181)) (lf 3326251)) (node (node (lf 5838921751) (lf 100067235512366) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 909828286174543928) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772246187) (lf 7748434241857140441124) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 10805813393) (lf 9150449847353957941294) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 747672308155727880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 1098979471933243440) (lf 8121147447) (lf 8121147447)) (lf 963877533915988008))) (node (node (node (lf 13221666949) (lf 6862891436130552741904) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 107764958093380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 7453313345080875483148) (lf 16443416787) (lf 16443416787)) (node (lf 2105593) (lf 7748542345840383574084) (lf 2105593) (lf 2105593))) (node (node (lf 26939175854093) (lf 837755296490618908) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 105014366699556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 7231952420594004721684) (lf 1925283) (lf 1925283)) (lf 3277117)) (node (node (lf 10537361555) (lf 16643981364) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 1062957271447494724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943791) (lf 8707745998485074772004) (lf 16040943791) (lf 16040943791)) (lf 3408249)) (node (node (lf 10773348921001831055364) (lf 927847081589604404) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 9002812823478508863496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130745) (lf 1062963868517138480) (lf 16712130745) (lf 16712130745)) (lf 14362894422))) (node (node (node (lf 9740061023700435124228) (lf 119856431841296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 63225878470707) (lf 945830694914506760) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108003719927611542) (lf 9002893890470824935436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490065) (lf 9003074071839315427408) (lf 3490065) (lf 3490065))) (node (node (lf 936836693155233932) (lf 7896134290838605381660) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362543145) (lf 882796792805621798) (lf 4362543145) (lf 4362543145)) (node (lf 15906676933) (lf 7674728321559367811092) (lf 15906676933) (lf 15906676933)) (lf 3227975)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 1098993765584724050) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7718199347) (lf 6936777503711955402790) (lf 7718199347) (lf 7718199347)) (lf 878287698908119056)) (node (node (lf 127005875364007) (lf 9150449851752004452406) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 7748515291257270468616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846119099) (lf 8707746006181656166450) (lf 16846119099) (lf 16846119099)) (lf 100066497314868)))) (node (node (node (node (lf 1138823) (lf 105564055928896) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 7896161339924160348238) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712273) (lf 6567779557548658819084) (lf 1712273) (lf 1712273)) (node (lf 1056887) (lf 8707755016679445807160) (lf 1056887) (lf 1056887))) (node (node (lf 13624500363) (lf 7896134284241535614992) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 909804096918732812) (lf 64324987412501) (lf 64324987412501)) (node (lf 2072733) (lf 7748371182666264117268) (lf 2072733) (lf 2072733)) (lf 3227941)) (node (node (lf 46732801187861) (lf 819747494782468136) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393267) (lf 114355585286192) (lf 138001394393267) (lf 138001394393267)) (node (lf 136354878750888) (lf 828752495148138532) (lf 136354878750888) (lf 136354878750888)) (lf 3293523)) (node (node (lf 1269903) (lf 138553095848026) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 7674512142180183867400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905641320661) (lf 846774590507466800) (lf 136905641320661) (lf 136905641320661)) (lf 927831143905607708))) (node (node (node (lf 4630618117) (lf 981902379597906006) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 963886876006727764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 936825693676109836) (lf 1744981) (lf 1744981)) (node (lf 2023615) (lf 7674755365147364638780) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 10469408796) (lf 5301723143) (lf 5301723143)) (node (lf 65424633258023) (lf 882786897200971796) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187)) (node (node (lf 14429642887) (lf 116559910174766) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 882808887433527356) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314408036) (lf 7231952429390097743908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3441009)) (node (node (lf 1319057) (lf 9298086850338686091310) (lf 1319057) (lf 1319057)) (node (lf 14027382921) (lf 8707610875103090622472) (lf 14027382921) (lf 14027382921)) (node (lf 16712130775) (lf 1098981670956531760) (lf 16712130775) (lf 16712130775)) (lf 1335348))) (node (node (node (lf 4764803079) (lf 702640714223419408) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688745) (lf 860277697908342792) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 9002839847275296391180) (lf 134704470319253) (lf 134704470319253)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075))) (node (node (lf 44533509398541) (lf 85769423585308) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 882810541331480612) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 7748461254658811691028) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 14698373275) (lf 116560447045686) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 936857580520210502) (lf 1564735) (lf 1564735)) (node (lf 1076488969238724782) (lf 8707800041680603316260) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 1116998268757737524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436432397) (lf 7674674271766769500168) (lf 5436432397) (lf 5436432397)) (node (lf 1153058410315284664) (lf 6936804531906789441586) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1597552))) (node (node (node (lf 9731907717) (lf 783705503489703952) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 860268902083624972) (lf 102816619585683) (lf 102816619585683)) (node (lf 189124053745748) (lf 7748542315054057996300) (lf 189124053745748) (lf 189124053745748)) (lf 3375385)) (node (node (lf 3422724115) (lf 7896161312436369653788) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719529) (lf 105014769352746) (lf 106115288719529) (lf 106115288719529)) (node (lf 15369543845) (lf 9002902902068126203924) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 103914386137229) (lf 138551351017536) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197728441) (lf 630578717843881992) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443662515) (lf 7231970444888118886438) (lf 16443662515) (lf 16443662515)) (lf 819744752043212816)) (node (node (lf 8486322021408760414342) (lf 9298023806540972556346) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300559) (lf 9002920909869565952008) (lf 114912858300559) (lf 114912858300559)) (node (lf 14020102025499227619436) (lf 7748542335944778924082) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 138551552344116)))) (node (node (node (node (lf 1204363) (lf 954876383787122766) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 9298113889528636407886) (lf 12416524453) (lf 12416524453)) (node (lf 102157552558725185994768402) (lf 7305649320498383061004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007727) (lf 8707800052675719594040) (lf 1007727) (lf 1007727))) (node (node (lf 86321394720907) (lf 7896161305839299887120) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 1062926485121916940) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 6789149498030877360148) (lf 778327) (lf 778327)) (lf 3162407)) (node (node (lf 954848892909928580) (lf 7822347321140702724136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109979) (lf 860290894866645042) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040960235) (lf 936838887815643172) (lf 16040960235) (lf 16040960235)) (lf 3277145)) (node (node (lf 1564815) (lf 819750793317351470) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 738665108900970504) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104664461525) (lf 1062947375842476080) (lf 139104664461525) (lf 139104664461525)) (lf 963859940924637212))) (node (node (node (lf 9463472261) (lf 119859854573658) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 981902374027870294) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 6936777489418304241676) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658067569) (lf 9002947960054632546364) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 113260167282716) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 936830092729516052) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876163) (lf 7231925398996240449556) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 172041) (lf 138550143057966) (lf 172041) (lf 172041)) (node (lf 68723570810909) (lf 891820484734795844) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913375466) (lf 9002839860469435924516) (lf 16913375466) (lf 16913375466)) (lf 3539313)) (node (node (lf 352291) (lf 837769590141796404) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 882780298319101960) (lf 1613961) (lf 1613961)) (node (lf 16577781975) (lf 1098986069003108400) (lf 16577781975) (lf 16577781975)) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (node (lf 35737416572945) (lf 860285394489851912) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 7674692288364302270476) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178761) (lf 9003074065242245660740) (lf 3178761) (lf 3178761))) (node (node (lf 82209907429036952849072136) (lf 837755300114546716) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136309) (lf 945860936114782244) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 7305757411287486660628) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 33537050976269) (lf 138550679928886) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 945866978798223434) (lf 516143) (lf 516143)) (node (lf 13577312605488510795824) (lf 801731996492890150) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3506557)) (node (node (lf 30239724199943) (lf 1135020364117164084) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315529797) (lf 7305757404690416893960) (lf 7315529797) (lf 7315529797)) (node (lf 16980599027) (lf 9002839868166017318962) (lf 16980599027) (lf 16980599027)) (lf 16913031292))) (node (node (node (lf 2885787659) (lf 9150368766067990708240) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 747674510333100044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12765696389844702937114) (lf 9002947933666353479692) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391773)) (node (node (lf 10403094675) (lf 95668786282536) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 882798991828877354) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892551) (lf 7748569341049868779540) (lf 1892551) (lf 1892551)) (lf 3457357)) (node (node (lf 6936696433977169445004) (lf 136353267253326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 7231754255613330292744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846315699) (lf 7748542329347709157414) (lf 16846315699) (lf 16846315699)) (lf 927848735286345744)) (node (node (lf 31338833174565) (lf 8043708263219759530048) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071971074416656526) (lf 666609713886167052) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139105067245757) (lf 9002956961756329164850) (lf 139105067245757) (lf 139105067245757)) (lf 954870335600754742))))) (node (node (node (node (node (lf 155655) (lf 1135007172595253302) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 9150539929242110165056) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465169) (lf 7305577262904345001996) (lf 5436465169) (lf 5436465169)) (node (lf 141304224653501) (lf 7305793459875714990136) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10403029131) (lf 7084369458605781860368) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 860288693293219852) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020317460381850) (lf 6567779561946705330196) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359007)) (node (node (lf 12013756563) (lf 113260972589096) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261800) (lf 105015306240048) (lf 136352328261800) (lf 136352328261800)) (node (lf 2040039) (lf 6789149506826970382372) (lf 2040039) (lf 2040039)) (lf 3490127)) (node (node (lf 778267) (lf 136353669906516) (lf 778267) (lf 778267)) (node (lf 614467) (lf 6051198663690790535176) (lf 614467) (lf 614467)) (node (lf 68727597867061) (lf 7231925411090868355114) (lf 68727597867061) (lf 68727597867061)) (lf 89619862257680))) (node (node (node (lf 7158066364012550996100) (lf 1135020366734786638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380318601250) (lf 981897975981359182) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092925651) (lf 9002749775282748817420) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105591) (lf 7305793462074738245692) (lf 2105591) (lf 2105591))) (node (node (lf 85771571798154) (lf 963849492611383312) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299797) (lf 860280997248581652) (lf 64325524299797) (lf 64325524299797)) (node (lf 17181573280) (lf 9002776801278559600660) (lf 17181573280) (lf 17181573280)) (lf 3162411)) (node (node (lf 1237015) (lf 954855487496159272) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 882810542673657912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943787) (lf 7231925407792333471780) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 270353) (lf 1135002771930906670) (lf 270353) (lf 270353)) (node (lf 15503843527) (lf 7674584199774221926408) (lf 15503843527) (lf 15503843527)) (node (lf 1135041812513980628) (lf 909828284765110320) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1135014318951071772))) (node (node (node (lf 11074117765) (lf 1135043458626453624) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 9298276023513268551766) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 9002812825677532119052) (lf 7852433429) (lf 7852433429)) (node (lf 17249050873) (lf 8707755023276515573828) (lf 17249050873) (lf 17249050873))) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 1098959680724262932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 8707664924895688933396) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 3959660571) (lf 14227767348) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 945863686705791044) (lf 139101174472861) (lf 139101174472861)) (node (lf 7584210991) (lf 9002857874867945439268) (lf 7584210991) (lf 7584210991)) (lf 3342709)) (node (node (lf 1466531) (lf 954865381221548084) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 7231925392399170682888) (lf 129207314800843) (lf 129207314800843)) (node (lf 13872528070710259515448) (lf 1062960569982206000) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 14228414548))) (node (node (node (lf 1122313) (lf 113259361976336) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 891787499385962504) (lf 1466419) (lf 1466419)) (node (lf 118211594469526) (lf 7674728317161321299980) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244301) (lf 8707809069770579001418) (lf 3244301) (lf 3244301))) (node (node (lf 114909770817677) (lf 9150449837458353291292) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023605) (lf 860285396503117862) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876165) (lf 9002857866071852417044) (lf 1876165) (lf 1876165)) (lf 3342661)) (node (node (lf 10478020865789331144716) (lf 138550948364346) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 1098992666073096272) (lf 1581121) (lf 1581121)) (node (lf 7852679219) (lf 936839987327270950) (lf 7852679219) (lf 7852679219)) (lf 3441023)) (node (node (lf 100617059377319) (lf 1135026961187029044) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 9002857859474782650376) (lf 1695823) (lf 1695823)) (node (lf 16846315707) (lf 7453367409167124955186) (lf 16846315707) (lf 16846315707)) (lf 981891932828155950)))) (node (node (node (node (lf 1204357) (lf 954870335869190202) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 9150548936441364922432) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1712335) (lf 8707529812508821061644) (lf 1712335) (lf 1712335)) (node (lf 16980484285) (lf 8707746009480191049784) (lf 16980484285) (lf 16980484285))) (node (node (lf 13624270987) (lf 864770300809052176) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 882782499154460684) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698586269) (lf 7305649324896429572116) (lf 14698586269) (lf 14698586269)) (lf 3522847)) (node (node (lf 3557007381) (lf 11275206696) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558541550665754) (lf 107764957872176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711983273) (lf 6936741473815424745508) (lf 16711983273) (lf 16711983273)) (lf 3195219)) (node (node (lf 1319055) (lf 138552827412566) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 6936642379230459625480) (lf 1663171) (lf 1663171)) (node (lf 112434528969722038816768052) (lf 7674728333653995716650) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 116561319690324) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 1135020364117442638) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929188018558074372242) (lf 846753699786522636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056431) (lf 8707746011679214305340) (lf 2056431) (lf 2056431))) (node (node (lf 3154255887) (lf 1116971880479064080) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 828743701672427540) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 882786895388868628) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 12282159251) (lf 102266258800686) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 936849883938816056) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941613) (lf 8707664933691781955620) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 12953329821) (lf 7822347324439237607470) (lf 12953329821) (lf 12953329821)) (node (lf 14027382981) (lf 6789149491433807593480) (lf 14027382981) (lf 14027382981)) (node (lf 7986667575) (lf 882808885621522480) (lf 7986667575) (lf 7986667575)) (lf 92369916395560))) (node (node (node (lf 13221798021) (lf 7084252365015470014480) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 630578720997998600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 7674674273965792755724) (lf 14295916693) (lf 14295916693)) (node (lf 17249018049) (lf 8707773037675025088580) (lf 17249018049) (lf 17249018049))) (node (node (lf 26939175854089) (lf 864776894657495068) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 860285396368900132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 7305739396888977145876) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 10537361547) (lf 16912449588) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 1098986074036666436) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911055) (lf 9002893903664964468772) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 88255274414891845003001860) (lf 954868679756480564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053962173196812426) (lf 6936804508817045258248) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17249018101) (lf 1098992666072973360) (lf 17249018101) (lf 17249018101)) (lf 14631067738))) (node (node (node (lf 92918464454791) (lf 9664593936) (lf 92918464454791) (lf 92918464454791)) (node (lf 92484965266054652776169490) (lf 1062924286098661384) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 712789) (lf 7453376395475658784780) (lf 712789) (lf 712789)) (node (lf 3522833) (lf 9003074072938827055186) (lf 3522833) (lf 3522833))) (node (node (lf 936836693155233928) (lf 8043708243428550230044) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023593) (lf 936839988334166054) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676901) (lf 7748515297854340235284) (lf 15906676901) (lf 15906676901)) (lf 3260743)) (node (node (lf 10537361549) (lf 119859653066816) (lf 10537361549) (lf 10537361549)) (node (lf 96718788228421268288176160) (lf 1099008059235991647) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577896691) (lf 7231925408891845099558) (lf 16577896691) (lf 16577896691)) (lf 10939924496)) (node (node (lf 6715398561535624495238) (lf 8043708257722201391158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929432590) (lf 8707745983091911983112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072701) (lf 9002893911361545863218) (lf 2072701) (lf 2072701)) (lf 116561319460916)))) (node (node (node (node (lf 1204359) (lf 1116998271643877440) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8043735292514105196622) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 6789140486433576091660) (lf 1728595) (lf 1728595)) (node (lf 1056879) (lf 7674755362948341383224) (lf 1056879) (lf 1056879))) (node (node (lf 1155085) (lf 8043708236831480463376) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 936825694683004940) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980287645) (lf 8707601874500905631764) (lf 16980287645) (lf 16980287645)) (lf 3260709)) (node (node (lf 83418980840616371454885892) (lf 837761893560385576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 129755190755376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 846766893926055972) (lf 1925227) (lf 1925227)) (lf 3342675)) (node (node (lf 1564827) (lf 16643981424) (lf 1564827) (lf 1564827)) (node (lf 1026937276495052932) (lf 7748299118475156291592) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104933028069) (lf 882803388063301680) (lf 139104933028069) (lf 139104933028069)) (lf 927848736091652124))) (node (node (node (lf 2483200005) (lf 117658683834454) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9150548947436481200212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933445) (lf 1062926485121531916) (lf 5704933445) (lf 5704933445)) (node (lf 1958079) (lf 7748542341442337062972) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 891817739512496148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 1098959680723877908) (lf 1892581) (lf 1892581)) (lf 3277107)) (node (node (lf 14429905047) (lf 119858445107246) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 909830485197799484) (lf 35738221977629) (lf 35738221977629)) (node (lf 138554371817700) (lf 7305739405685070168100) (lf 138554371817700) (lf 138554371817700)) (lf 3457393)) (node (node (lf 1581217) (lf 954858786031042606) (lf 1581217) (lf 1581217)) (node (lf 1630345) (lf 801715503818473480) (lf 1630345) (lf 1630345)) (node (lf 16712130743) (lf 909834881834975280) (lf 16712130743) (lf 16712130743)) (lf 1597492))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 860278797419986952) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416773) (lf 7231970430594467725324) (lf 16443416773) (lf 16443416773)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847))) (node (node (lf 44533509398537) (lf 1134992876326256668) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 882795693293994020) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 8707691946493453205524) (lf 7852630117) (lf 7852630117)) (lf 3473729)) (node (node (lf 8043618171440365453450) (lf 119858981978166) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 1062958370959122502) (lf 532543) (lf 532543)) (node (lf 62129722499121) (lf 9002947946860493013028) (lf 62129722499121) (lf 62129722499121)) (lf 3375485)) (node (node (lf 125355399856260) (lf 1135012667535654964) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315480645) (lf 8707691939896383438856) (lf 7315480645) (lf 7315480645)) (node (lf 8389615707) (lf 7231952437086679138354) (lf 8389615707) (lf 8389615707)) (lf 16644333688))) (node (node (node (lf 11342585993) (lf 7084333429808762830864) (lf 11342585993) (lf 11342585993)) (node (lf 133603213631667) (lf 666609717040283660) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 8707773006888699510796) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 5570207763) (lf 954848890426392604) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 860285396771553322) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912794663) (lf 7674755343157132083220) (lf 6912794663) (lf 6912794663)) (lf 3244363)) (node (node (lf 10537312397) (lf 116562057658446) (lf 10537312397) (lf 10537312397)) (node (lf 869299194305118368) (lf 6567671468958578475016) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577880275) (lf 9002857875967457067046) (lf 16577880275) (lf 16577880275)) (lf 878301992559493136)) (node (node (lf 8486322024707295297670) (lf 9150539925943575281722) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 9002956938666584981512) (lf 131405532717255) (lf 131405532717255)) (node (lf 14020102025499227619388) (lf 8707773027779420438578) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 878307492667850806)))) (node (node (node (node (lf 1335435) (lf 963883580894396494) (lf 1335435) (lf 1335435)) (node (lf 11342749833) (lf 8043744299713359953998) (lf 11342749833) (lf 11342749833)) (node (lf 102158438002440724053245970) (lf 7453223273088327909388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1007711) (lf 9002947957855609290808) (lf 1007711) (lf 1007711))) (node (node (lf 86321394720901) (lf 954842293356625936) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 1098983321835044876) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 7231871355800711905300) (lf 778319) (lf 778319)) (lf 3211559)) (node (node (lf 116558702747794) (lf 8043708250025619996712) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010609527555859234970) (lf 882810542271004722) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16846266603) (lf 1062939679261065252) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 855771900466610318) (lf 837765192095268910) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12027736546106338197510) (lf 6567779555349635563528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9298276040563618513108) (lf 1098976173398310960) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 963877533110681628))) (node (node (node (lf 10000343173) (lf 1117012567442522202) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 9150566962934502342742) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 7231925394598193938444) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658067521) (lf 9002956967253887303740) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892722831) (lf 116558702215196) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 945860935041040404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876131) (lf 7305712375291212873748) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 466965) (lf 12214255668) (lf 466965) (lf 466965)) (node (lf 11658900736126696767540) (lf 909834889686761540) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138554371817700) (lf 7231970443788607258660) (lf 138554371817700) (lf 138554371817700)) (lf 3178869)) (node (node (lf 417827) (lf 864791188308672564) (lf 417827) (lf 417827)) (node (lf 1712265) (lf 936823494652854280) (lf 1712265) (lf 1712265)) (node (lf 16577781943) (lf 936857579513495600) (lf 16577781943) (lf 16577781943)) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 9664102416) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446953) (lf 860288693024784392) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 7748479264659274694668) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211529) (lf 7748542346939895201862) (lf 3211529) (lf 3211529))) (node (node (lf 79724190736521) (lf 9297996768450533867548) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543159) (lf 1062939679261450276) (lf 4362543159) (lf 4362543159)) (node (lf 7852564517) (lf 7453331363877431509012) (lf 7852564517) (lf 7852564517)) (lf 3178821)) (node (node (lf 85835946946058649289785356) (lf 105565599039546) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 1062960569982378058) (lf 1581247) (lf 1581247)) (node (lf 111225898279995991998988336) (lf 828753594659766310) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539325)) (node (node (lf 56628540203047) (lf 963886874261880884) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436383245) (lf 7453331357280361742344) (lf 5436383245) (lf 5436383245)) (node (lf 16980599019) (lf 7231970451485188653106) (lf 16980599019) (lf 16980599019)) (lf 878301994572759086))) (node (node (node (lf 5033271307) (lf 864770297587728400) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 860280996711710732) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14698569931) (lf 8707809035685718540300) (lf 14698569931) (lf 14698569931)) (lf 3440925)) (node (node (lf 12013707411) (lf 11274715176) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 936842187357421610) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892519) (lf 9002947938064399990804) (lf 1892519) (lf 1892519)) (lf 3359055)) (node (node (lf 270363) (lf 138552290541646) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 7453115184498247565320) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16309182643) (lf 8707800042780114944038) (lf 16309182643) (lf 16309182643)) (lf 954852740864573456)) (node (node (lf 22542605918217) (lf 9150512907644345892928) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071971074416623758) (lf 6567707499954620760076) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139105067180221) (lf 9003074055346641010738) (lf 139105067180221) (lf 139105067180221)) (lf 100066497790006))))))
set_option maxRecDepth 524288 in
private def p23777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfba210c38908413d3e1c58f4e9e7b0d8479e437f836e0dfa792c1c31e4939ce1c58e729e5f0e2c7974f1f86c23c7a796c3911e593b862828ee09dfb06cc77e4edd871e3b72767c38f1d9d3b1e1ac8ec6824b07040924e65871e399275ec3851d791cce1b0873284970d9412541d38382074a117c1c5045d08ce0e28232846307141184f67871e39ca1cbc38b072d0f2e1c783ca87930e3c1e442cd86c60b32168c36305a10b4e1b182d288570e44215432786c20c9a190c36106410c7e1b0831e83eb070c0fa41f1838607c20fbc1c303ed08d60e2823484f3071c13c427d838e09f2219c391086510b61c8842c83df070c0f742cb86c60b2a167c363059d0dbe1b0836e8503071c140427b838e09ea13fc1c704fd08de0e28236875b0e341d643cd871e0f321e7c38f079d10c61c8843086f30d7c1bc437b86be0dea1bbc35f06ed3d2e1c68f4a9e33071478c4f6589e6075277dc1af1df53b0e0e38ec29d23070c748445d809a11727b1c4e50b4119e63a886789ec313fc0fa4f5f8202048a7aec249018a02f403c46898d1206227adc03907293d6627285151eaf130c2d046a58ea21a92360c7510d813d562c783950dca1d127a9c1af06f93d4633987449e9f13b41cb4f4d8c72091c0cf4f4b80ca14141d64f49818a0304013439587060e527a3c439088e110c6774f45838213fc771800b03e93d0e0d2832d1e83051c0b146858dba1a1279fc14b0bb6106423d4f3d8bc60c823a7c7510e9d3cee27f85149e73017401f807898f30f5c1f18c789e1713d47854e5b99e610ec72d4f3787220e2c22f4f319e62231a79ac5bd075211aa799cce71c7e10fc7184f3192e60cb44b2432386c20c8a356c6cf0d593cbe02783969e5b04042184f2b8026006c03c4f299e463c92793c01700f13c9602e81f49e47140c280863884e306fc1384f2186d2224450989ad84b626b24fbc8f913ee0cb45034f1f8bc60c8a217c391085d198e39486629e3b070c27f81f0864b0d841924f1b86c2178c1924f198a5a025411a4f178c76161c2fb424f86ca093a78ac35f035e0dda789c5510a9a134a788c1bd00fa08aa787c141027a30021bfc65106fd035606a8bb901a630b206ac0d501ae2de24eaccab027a2ee24e1c9ed13aa26fc17889c293ab0b7c17189d49e1b18f42fb41d78382075a372c7290dc919ce394867283af011c0eb4f0b809e1bf22d4c5050b513c2608a81629e0f138c27f85de9e0b104c05f83fc9e070d7c32881b706f53c0639c87370ac13bfe32881b706f93bf605e80ec9df70d1c77cc64b06f93bde31f836c9deb06cc1be4ef39a32155c6a54ef18bbe191c31c4eef836a3b42774c6511dd13bb60a0813d1999174e2e685d30c713bae04182288d671d4c35940f1827a3012075c0f1031e03aa0eac1c100960752774c1b7094d3b9e77384df09b63972773cd4d09ae353a685c2090406342a6b1cd1903fe358a772c4d30b2614da15cc35b05711b8632f86e09dc713a437e4061871a018406483ac9dc30af42d44edf89d2011c37e4edd81160f2a64dcc8503fe326a33ec75b0cf91bd637a86fe8bbf177c2ee84d29db706cc768c0bd01dd02ae68e8d6703fe2efa053c0a7001a02aa0f9c1c303e5399604583cc8b53070c2d44e4b9b9a0f5c6e14c7b86be193c17b837e98e731cc72a8ed11c9531ce63983d907ae31ea639ce6507c631ca76cc35f06fd3b5e27285d10a293b560c280da9da7052423e4ed187b60f5c6334e8981923a22767c08b079d3b362718ecb8a4214ea764c0451d16009a763c5db02960c3a762c3610bda18e2761c57f021609f2760c0bd036603a275fc295089203d408b4ebd89ee015c1d04ebb83fe3ae60e6806d0d26197e3aa865e9d6f06e475ac2a503a13ace022811a9d6303940514eaf81fe3aaa756c1b50ca210542534eab808a05d408d4ea982f602a2753c6550dbd3a9630781329d4706e401981d09d430c5c0cf472f8e921cba74fc2a51d3b17cc2c84e9b89be0aa40e84e998b8204dc23446718d2e1cc43384e9783121c843ad86889d2b17242e786389d27063c0c6824f0c660b42092c4e903a5047e092800f023d3a361c78e8c9d2313fc10b82c300c607d2747ce8b02353a36296809507991cce2f58320800b001400187329d1703f407d819e9d13154c1fe424d86ca0932743c55308013a160e38e848e67159c13847138d461bc639486f08deb1d8c39946e98ea61bd232ac6550dd11bf60e081d48dd71ce437e445d87161172353c7530d4d196632c87128d6f196435b46578cae1baa35ac4f50a811a7e34f87550d691176278845d072d09261b282488d531a7c3aa86a88d3b1d4c34e45418382075a29ec131026a009a099c541097214f2097c133025e009a1bec35f06f916a603281f486df0d0c0d7837c80e70d5c1b7406f80de01cc01345a38b5212ec2d149ed85d60b9416d89ec9d0b03fc2ba827c9d073a0c70c83e31c113a0e1ed83d91c1d39fe1f18e28839b06e40e64e7b8386130c13b81f69cef39ec73b8e7f1a8e0a146f14e7b9cf60a6c14182971a6139e673c829b052e3482740c62b0c4a05441914e7f85120a7c6924e7d9a2e0a4c6ca4e779cee39ee73d828f054a348a73dcd3d0516377273ccd15054a36b273bcd331baa0a4c7024e7580be018c0cf487d84b2098c43e4e7380920e5a738c0450245) (q (ReplayFast.packedGroup 6 0x295e7b9813d14ad3dce26a8f73159213841de8aeaa07b2b247858aea92330d8c1af82fd123140ee1b0836301e603d413c8ae6a06f15cc7964919a06e0d7c57482e105be246281cc36306be0bf281bd02f15ce40dc564903315e20a5477b8aa4a06f40bc573836306be40d61429030a06740bc573836306be3d94552828720630bf45744ae584a22b92817c36106c609ec13c8fef097615d40078aa50dfa2bc41548ac8a05b0d8c1b2805d03dd3fd62a38ff49f1719140d582631f1540ae0e281c3049515e62be8578a05317642fc502799a6387c1548d38839700dc0e550258132068c0b250238c52129a810c5230a6d407e0c984868a9302dc2a4501d8c8e16642ea501b8c9a17527bbcf7706e140660a385d9061d405e2df82d28b5f16bc09682baa02b06cc806c2fb2019404e1278f990c520dba808c33512c51cde6a28be5041236ca311c5590e6e188a807c4e1072940363278ed89d9302240e28ec8a01716b417185c6821304dc2364105821204140cf50098a66266a803c00b002a02a2802c1a9067218fc172836ca0070d840a8819ea003154c06483fe9fff3fbc73b4ff981123ebe29182329dab15d42d2415f834618f404c8fae819f068c33686831da903360a383590346033c0af80cd01a21a1c33c8142819f19fc33d86790cb6033c0a1437f9ff2265c1bf89729fcb154c7f24ec784920664169437f86fe0d0c77f437f86fe3b1a7fec52b04693b1e29985ef129a04cc24985a31ffa261a1bfc533129a0d7c31e837f12ca3fac2ec82f50bf2256c3ab82690d8a3b1c24689929ffb162c6e94ff99ff221c27fdc10f0342058a7fcc9970c7a17bc4a680a70266231c29980990346043c607811f02d21a0c244875d13263fde2eb85f89feb096c2af46cb8d96058a7f9c29317853fc61348ec68d730aac35c86769fdf03fc13c4fed826e11aa49dc25b12753fae13089109fd3093c0f481eb06053f9e7a4824e9fcb03241274fe3802e046a384c68b0e113f6e17a8ed90c4e18a47ed4fe1822a05a27efc68502c91b2e34186ca9fbb1a142fb4fdb83ce093c0cc82d09fb3109474c4fd783b60b646af4f4d81923d327eac0491e9d3f4e02c80789fa306540774fcf8cfa05927e6c0ff02413f2e03b8eee9c97392c6dc4fc9836a3f1e32484a69f8b12e426485a48083010427785409f8701cc0b28fc18d061b627cacf9507293ebe2998fae9f7f063c253414f829a053c0134ef983663be2380c7210e013ef61ec8dba9f7716e431c4fb9878615262a483ec8af315e431c4fb78a463ed6271853a9f67012c2a04fb18bd60c927d7c0af0a8e3b927d6c1951e353eae0a3832d02c93ea619d863f00e53e9e31783249f4b148c1184fa38c7e3e860398f9f8bf23e763a186d29f371c1c3964f998492093c2a682349f2f06147c54f958d361b9a7c9c5db078611f27c8c6491ec13e3e2f684869ee315147b84f8d808a028a7c5c0731eee036a7bfc0bb01dd1d7e299863d0292175c1e185f91efe11f2342c6850ebd3e2603b80ea9dab3b540b24f8789fe07ca7c2c1b1094d3e0e2a283ec9f03175c23e4f7f8d9e1d727bec3a507f53dee08881628c2f0e941ff85638c6611aa2aec5630c2e15727bcc64500e53dde33686d89eeb02f41264f7380821bf27b8c0b107d93dbe04580a89edb0f74618473d8db61cf27b5c4431b453d8620a8f55836a129a23dc41908f519be33787269e9b154c1264f3f81ba3b4c2b04f298cb21b8a783c35f06fd3bde0258ee280b736ac6d183e31859016602c805b033d06260c4872c9dd70264299863d03463b9606d855f1da719bc39e4ebf802a01e275dc4dd1ea93a7e1d8846a9d370e942354e938bae1ca272dc0b101b9358e68c84dd1a41342e06082488ed701047714769821615fc13f476786ca3d323b2c4eb1dc91d8e0e18f608eb7070c7944759805e3aea3aacf471cb51d4e6858d628ea3137c74f474989363cfa39cc1c31e0d0d5e1ab8ef68e57146c775472989363b4a392c1911d251b7601b8e9a883f00e475f426f837e09ba0e5c1b903950dc61ab8370844f06f4113422b837a08aa114c1bd04510f161c383c487370e141cd43a1870a0e8215dc35b057507960dd81e483c306ec0f041e38376078a15bc35b056d073e0dc81ce83a306e40e84273837e09ca1b6c35706d90dae1ab836a87130e2420f439d870a0e721cfc385073d0e8e1c283a288370e2420d44238712108a20ec389083911e624d847888fb126c23e43ed893e0fb2345c6dd0d151b6e36e86da8cdf1b7433741898e560622341c72b0d051c1e39587068d9f1cac392466d8e5619b2004c6cf00111a6e367869a8ccb1b3c33247158e521c5239bc7390e6d1c1639c87048d771d4435d47438eb61d62390c75b0e411b1e3ad86c68d731d6c35c468d8ec61a3232dc7630cb51c7e3b1871e8dff1d8c37f46c58ec61b1235ec7630d791cc639887428e3b1cc438e46cd8e621b3237bc7490ded1ac63a486b08ccf1d24333471b8eaa1c6a385c7550e151abe3aa86ae8ca71d4c329470d8ea61c32311c7690c451d863b286228e5b1dac311468f8ece188a346c7610c4512d639684b483131a340c4468b8d1e0622343c68b0311196e34381888013196c00446538ca6002275ac1b909ae3ad27b4c04d08b20e5a187c359061d11ee24d847a87d7127c1f543ef893e) (ReplayFast.packedGroup 6 0x1441aa830b0a32089c1158273067e0d041378535047e08f404085690ad619140ad82b30311245e1b0891715322aac14589c7061626fa54cc4e1007629e6151904c922f245c2228aaa922f245c22289be94e30cbc4a149bfa0822a9a48bc28b06160d841b189bd00a20d944cf82af04762c241b08363137a01441b2899f03b640c448b48cb8336232c4df8ad1159e29c4569828f15c20d8c1af85d1060129c61b089bf15a6066c5678a7920822b2c185805106ca29c44cf49bf953229e24cec3f1011611fc1e548cb94f22b3c54c8ad305060144157836306be26fc1b48acc8963078425882708337066c4ce8a79208e0d841b182791fde09ec00e857511962a661b0835f02f60d22465c36109920d9411b8acb15c22b7456a8aa3087e014456982a7119629c611d8acc91970d841b2835f1346267c4d0832f065a269c24b88ca933b0d841b1905d04f612ec4ce81d7153d26761b0836304f209ec25d84c906ca007411b8a5500a229c454c81d714fe2a0c11d82a106c60d941af899d05be268254cc1d714e929c61b0836304f612ec81e81d7043a2a1a525c69d03c52496028836506be292a0cdc2670336138426f903e8337066c8298a71165629540cd905314ea411c54c803b124a0144833c1fb1505414e1b0836304f23c86007801d01492dae00a80a4957f003c186c01d0145066e595803b14aa411c028819b05aa07f47908abf20ba2b14186843d0aca073c34b873116d53c860cd8b2b088a014401d81fd053a41ba5b5c58f0b86420a55bc60f0a7d066e595803b14aa411c790819b153229d44928a71a0ba2a7a0cdc03b03362adc5388449055241ba538d05d0196411c0288b6b14e210fc8334ab781ca29463158191094d24961549053039d066e823819b0c6a2afc556905d158a10f48388a51044211a422f8925076e2ada838d047157e4174562843d01960144833c0530dc13c8602881fb03f20d8c1af82fd16112cae52a904704ce01445a38ab3006e3c845959053039e415e0fd8b0ea0a7159422080f70d221a5c3868731071211c42c74f21855240fa74ec4410aca3a72772c47107112cae133903e94ab0d841b18fee949708ec1b489309233073c0fd81fd1611223e1b0836520cd22262998ee4910f2bec43bc23b161d188e1b083650a46419a186c29f05522ab2158c2df1259014648c836306ca415c78e821304322cac829908b20ee014401d803114a901461b1836509fe07dc00b800b1e3a0864109805115c23a14567905915a60ac41b1836509fe07dc00b800b02ee116c08e42b1959a0da452a8a4b06c206741aa819106c60d941af80e9211229e4443887711120ac4289830d07c60f7c790888f0c82151c311505982f2046a028c36306ca13fc0fb801700a2002c78e81f9043213848388297050a41b458e8a5d160e046c0ba9059150941c6270836306ca3c740fc9071039d42360ba80a8a0e31a64372836306ca13fc0fb8017001641c4090507796560d8c1b28f1d043241da845cb2b06c60d9478e82192115414e595836306ca3c7410c90532117050409f8a50a0a72cac1b183651e3a086482990778282298a829c36306ca13fc0fb8017002a01440058f1d03f20864109905309ba41dc01883950dc21b9c065869b014a422414f81cea1132b340688a78a0ef137483b8a54a10f00ec7ca81cc8dc300c41ca86e100d9421626e9077853e415601d906ea0a710d40904b2b86c60d9427f81f7002a01440058f1d03f2085c10c821320aa2b445938a5f09c200ec0e686990cc601b459580cb01460d8c1b28f1d042e086452f821315a200ec0fc905509c2073434c8663165605dc1b183651e3a085c10c905296572cac5848a8700aa41da841c36306be270a343c6c10d0d420647e8257120941fe2608536a0fb05e408e507b89d6167c26485369353098c12d89a8a0f313ac305859ea0ef034403650758a6e41ce26485a0a0e310d41ca506f9f2a073a836c36106c60d94835c27b04f2130c834c01703ed40fe1b08363169e40fc58f5067811208da832c36106ca418e2968095046d415e2739056956f2afc2318ab6a0c3003c1cb505f8ca61a440e75057a0ae246282ec36106c640fa82dc6590ddd41660688eb8a0af0d8c1b2835f1ed23c741de82170a26270c829505586c60d94282806503ed414e52f813d1559414600a80a2a09f139c7b4504d9f2a0742825c47f1d9d412627884571ce5411e1b083630503042c2bf8280a08b148429b504389ce39ca820c36106ca08ba7d2c36106ca3e924d2c9d304ae269281fc57504f540ee27781d693970cb44e5503588b62ba60bb811e92332ba448c903386c640c61af8513060140be2b98f7389ca169246bc1771ce1233646788cd065e235a117c089045d2bc62b680f907112ba6574891906c60d7c28989c295cf115452bc1010241246652b8ae7205e2462575c1d115cb163c564c7310d2d295e52b8ac906c60d7c81a891986c624641af89bf122a0d945724aa58bde05641a64a5792320d8c1b2835f1ee640f45738f0b15d6295c48c836306be2bc477b8aa52076112481989bf0ace09c4359873f0b1e0bc4818503d86c20d8c13d82790976003c37e5033a05e0a545734a5794ae2bc426f84dd2079295e8198ac909c2295c575845d154940ce48c836306ca0d7c7b9d033137e2454572cae51339))) (q (ReplayFast.packedGroup 6 0x98c439500f821e033260ccc19201d417e17589429833139460c5057822622fa829c3f31d193ea613088489e2312e425b86371f5203a455880bd0aa9306631786290c22306428886291e2218a4299904c983313a460c504d922640f412f8ef512e9306627384b91831411e823886504be215a823c26104c6241281fc533122540f6489826110e540de4b890318a6625d2807c4e50a22403a808c0bd0491403e31786290c22403c8088f10a0330ce44a55011a01e404412f8913067223fa808ceff0c5224141308f6110c9403e2748d449fdb095c49c4fe9848615524b3cfe906720cac4b34fe992be0ccc4ba4d4192e60b944a64c5b98b60f5c62b4c1b9a8235241ed8c1a9a830f8c1eb8c1e983334fc1f183d707ba30646a08f971a853f0e1ec8c609f7302240524fab8b1616244cd4fa9831606540744f2f9cba39a41ec8c829a17155468583cc86433cbc1904fa1807a02927cbc3f31cc93d462c5894a9e233c447a889989e9f12e425b8f4e9f2b06b40744f93922622c419d89049ed309744b84f5192960ce419e897106de2312788c99912c63c441978f5312e13d3e12181f3002a08ca190c62f06420c8c121809104653cbe15e875a9e23231480889989e0303147f44e9d854e3a720afc40b02bd1d6e816875a9dcb110c5934e7b8066073205bc0b71f71052e0a58f9283b700ec0ed4e71866a4062395c1a51f511b760de872a837306e436e4b9f88aa40da5a1c0491edd146603e851904512cae2228394964f13741ca4ae188fe0f3a27dc5c11fd913e627c84fb0c712b762d682b895ab13a41114ad3811202141264ad1803a003c073817301452b3e14e82a117552b365668291055237ea566ccff0526330a565c21f0ed52ac605f819e954f044c47c4aa5954a044408789ce954b233c08988e09547152c2694a9f8c5e0ff254cc0b1081215141f74a87812612141e74a85811208d253fc90900d621a253cc1af06f529d60d28faa8c47188c2164a6388c62bc2526c26101b928de2ba85a0937f00041ca49a78de21a6235ac04f0d69268e2788e72933f11042c74215842a3c9248cc4c9097614fa48bc1751ce1232e21c8a36911f07e47854887803a046a3acc0530eb121de07f811a89eb13d4797472f87d219c238ac03f1e4e0482384c52304691b5e2ba845b03bd1b3630685a68d8f1c241f646b3809a3d3a34fc57501fe09fa339c2bd1d09077627081dc8ce3015c27b839e8c4712ec8304599896e41fa2b5c4ed1ed112d613184b48ad313cc0eb45359ea2164225ac6450a8a06ac20483711e021b5a258cf9d0bed0e1e11d81e28707102c04c81a30c7a0cec1318f971f850c962f6815506490d562548394800b137439f87450d661b940028394869b18fc2eb8fa086830af473d827c867f1c5477242ff80ae078a159c6c7061d09ce1398293052a2e1a139cb8b05522e7a137c5230a7509b629083cc84d714b41e7423f8a323c4211ec2bd03e9089e2f18610844b0af413e41098b8204220eec03b03a1076e019802f16f906ee022812303130074054411783f6073207ac47f1e59020601d900e80f7232c0cd807b010203d408b822505160a44558411789c200ec21a8aab14f22c7207ac08100f6232c0cd80f5022e07740dd41178312045a0ddc1bb09c200ec48c80508377138401d84351f29045e53a813f150d03d6465808109c200ec03d84350336089c5428a7501ea0a440ed8a9f022e19c40dd41db8ace0a4407a805120ce076a113c8cb010201ec0cd818903ba089621a81e189c200ec82641dd83ba2aac1548b2283770d841b1835f039e07e41a5859905fd045e21a836106c60d7c08b815903750206465819b01022a320ddc34d0b320c02040cb1f00a22acc04082af164e2acc81c813d0442298a040c05120ae00dc14880f500a208940f0407b9196020403d81ba83c3089c34881cf095a12a4138869f03c1089e34e86b309610896820888683772a340cd8b1f15660a441b281bb1346410457d887700a1076e01b84df044e073a0ddcab3088e06245a7407b8102232c0cd822514ea11140cd8a85037629fc07a829109c200ec1c1805106c20d8c1b289c1138e268c13681db039e1a4434d807a837703d41488445037508de32d86d0837701441b0836306ca27044e381bb1345089611284450312110c562422b834a3f0a112d041044a2a9c8208af70522251a113c36106be1a6434b86730e62045c5528590844b08940c48aab16460aa4583805106ca08ec4d1422583120774113805106c20d944b0893504d606ee11281ba83bb0a4c1488ac48377138401d83830376076c0ee905e844f0d8c4aa418986c20d7c0bd860d06990206465819b01022c745998ab10076138414881890d321b941ca84451561077e30584eb0b4d062602881cf03f62c32040c8cb033606440cb8081150a05f4145818880f701440dd836106ca077c0ee84b50ca6145c03d823683130d841af815b9282250c19688b48103232c0cd89171566066c58f828b00a20d841b2808115f60c2c43b899e810303d401b828b20ca188c4478b3f1696145c25c84c9070e136c0e886910d361acc0ad85ef0101056e02881bb06ca169c5a785670be612d413881df134d020601b828b149a136c0e886910d2e1a5435386b30d9a1cbc0408afb20ca2cfc1e98b43077e04f4531408181ea) (q (ReplayFast.packedGroup 6 0xaec25c8629121e099484789052146154c48381351cca101424a88b1034a0b5c1948d110c1a122c2488fe1121a24240dd867b0d0205241e181150e3e1bac1f28cfb087a11e216bc8b1120a18bc31486111a2216742cb8337121206ec845811505ce332a09ac2bb121e18a4132908f036a428c2a98907017a12f425d84b9096e18dc317891305ae22c47c98677069e3994299875f121a0554243819f020a1224484842f026a04dc0fa90ab022240448598ec919ad19de0da890f0c520dfc29984151c750b5e48981b50c52423c8518553120e241425e8533080a19dc0bd8629211e428c05e809f013a05348558e0305ae344233bc90506d2105470e4265812e0aec37884b9096e18a435c836703660df480188b10cee244c1a28a850cfe032c26a84b70472404413290a50d5e05b43498029039919de47f862906ce243c06584b909aa12dc33b81cd0d2a1ac413282390cff42ec2aa467783660df419482d5006e19dc488861b02cf059c0bf81688c37161c31e867f0d061d3c3ae8f170c36171a33bc037005e18f416a82f71202068409481430cee19f43a19046a00718a40d9817b06f91ae616a890f012e0aec48290a30c8a1ae48018329188a0d4c45881a506da1b643418fe189223f82622c0bd097a3112801c6b9121e241432290a305aa025c15d86f1097a18bc31490031162069419b836d0db21b4c3418743208e4134308859d1fc33f8448450478a6617ec1548168a00702f4622c1ad013a027c0a682fc8d7334444874675836a18a41bfc403094d053631b812f2006067c7cc814d03d6009a15dc6f1208e3da47838c4506fe08240fd82070d7223144a58f6910de23f42a9897b1dfe0dcc24f82bb132e0c0c238898d0c5242da15dc10f0652068c17b89590252050c06686750cee258c35e8743068a0aec15b89990c2a186c14985f68d7308241038f690c523d4c1b78efb1332252c4b1832910de069c35c90b9932e124c786c47313091ae617b849312b2261409482690b16044c35c8142988b0dfc7b48c451e0e09840fd885f1f52082410386291dfe0dcc786886105ee3fac238886b216f129c1d984fa9e1b0ca40d0810f0252050c33a86770d7a1d0c15b82bb052609a430d8863068a3c3481e4c4589ca0dfc7b48efb207a098431481af1db20dbc10481fb097631147f58473092621a2622c85f10c60bdc249886104f621a4134858b02262f346b88f3919910dfe2728f691e0e0dfc487490b852631121bfc37f1215427e3af890c92173ea442b88fd0aa6427c47f8633021e143418189111216161c2c4903d215b1244484490b922211c44858137217e047c227846886ff243c85681791ed242b41a3903d11fa154c84f885711fe0d0c1948367097642dc1bf8587217242fe6088cff01a20efc5cc50b98226124c48450b792060bdc249890104f62424134858b02263322856ceff1ed1429631786290c6641468288766a08f029c0bd9046a13f215c2048906a08f3da43148f53014d3ea67d488b091fb23f4487886f04a624e27b4d047121e3da4437509d82f60d4a5cdc06303e9080610682011735424625c84b71dfa42440765095811602926a6cd4d184a0f646a9476b84361daa032c06503e5414603190b8975703048524ba784e62eaa18bc195062e0922378c6f1174e1444314890f20a2423c84f886ea0a3243c314897104ba30667b0886e974f2e9c11086f1174e14344cb8c19060611c44c68ee9076a13ea60cc50d132e0edc182847109f626325d3c6f109d2306485b851106e6243c4a5850d132e13945d3886f00d642745d54ef3801641426aac41521251bc63788f070a2213a4378850d2159344647f825f1285343617289048de313a460c90b70de20efc77446f186e61bc45d3c41521291bc66aa850d0a223fac27384e5060643142ab84d5174e3bcc6ab80310de20954130820310be34342c485871e9e0e5481e8d110dbe0d1c35380a70a323082378c8ff10ae161c06886f1207935565d4850d0a223fac18190c51aaa035c86388570aa642fa862c3b32189431e06b840510cd431627d847110d6098448550c39212430613088688d57198c35548fd91fa42fe12a826110b942f6248811e861b011418650bb88263ba284dc2551255425625c84b721291bc684d8c208d53002c0b641e38d52078a351c6a30de23af285cc2c303e923f642b825b11f942de288850d060d42d61ed83ec82db021c0b680a8a15b422c82390ad1a76155c20a8d38a1670b7c1708904874319541d05093836a12e425b8eef212542c620a8eeea15f00b45d24317862e02447cc50ad85e20bcc48250ab92a2097c48050a98a66253a853c179023d429604482489fd73fac43850a3a146096412f88fca147241412a8930a14311c44c6509f84ba3c1c4b8509d8b12161c4c284911331342e1f98e8d1a15426e1a380a692cb403c4a6855312c9426642f82631285425e434826312d53c46788819901d1425676d909381de424605f8554a11f06cc76c508b92e6097c48850898b0e3892841c97320ff098c438500f927621c24b2c367065221c44ad897d06fe04a424f8347068a231c8078964a0ef24f412d8872a0e324ac12d885e86ff266c1bf887088231044077506f928e26242c38986861b05d4186811aa0cf419c12d825910c9419e498826310b941960bd80a6a0c3) (ReplayFast.packedGroup 6 0x58c0a4893704b621b234ac54f1545074e09a88fd20ce0c5c0e943ef9166096c42441d3826a074c239900e84cf162466c41d3926a096c434413583a60aec133813503a61a541f784278a26265a1f7c86f0aa625ec05887d30faa3c4c850855312f6127c31485430c663b24213846912b211940c6835b0b5a0e6425384910912100c4cc899107de18ec2eb8f9a8d2b099c4c281d30a26099c23989968bf7231419d899885571b5435d82aa84cf074c28982668b0338e47e18e2e8a9b004c01080a887d70cf445d4317836e4032133c1d304ce0aee20a8fca84cf099c84181350aa215346608553057611cc2389097080a124c05390830c82150c3198ba721320c5c432886b109206a46bf833707320db436c870709120faa18bc26312da22ec6888d7f01320c041d98c4e84cf3bfc0e987251e0e0b544b283290aa611cc238831704ce219c434849109261224439890710910c5e4c08491092612244c542679dfe074c3928f0705aa259423983290aa6099c4a289770922124c4bf88bd0c361a52133ceff0c663244320832903a63c1c16a87250aa604d4317849f0bf61244249848906a2254c09483171e2635fc213839915321c0c360874f15ba099c2c0858320151a56087809902cd0c5e0e281c3038e0c5c19345fb88e6190477f83291e0e0b54701812912ba262483785330bf61a54805495d86523c424abc75f1291254e4a988b712ba1d7c4ab4f119df60d1445f8939019a2582764c1e7026e3a642bf82d287d72a641f583c310d9380e23989549b03079c17c82d09983380c13187bf0f82134a648c391071a1192525c1c7072215fc2694563831a158a392c2f51fb6079c392498f8fae1f6426941d383a605947b4498b92f223044c7875f1315074e0b281d28eb707140e190108cdf15cc2d241d38aa63bfc19481d30922124c774848908061d6c525886f12f626644628991034e01ac05885d701320f0c394866f01b1292e130903d1f52219c483c75f10d91d6e48789071226427c45841d39dfe3c1c6c0854d0aa2154c09a863319823ba40e990a720ca292c76b83bf07720ecc3ad886f129601ac0898737173215fc7a3475b84c21d6c433811308de21ac23284290afe0f244368737078608246484a4b826a074c6c0855110ae23fc0898ed7077e0ee4525857f1e8e340421b87549d0718342d14d818a9a154409a8d811c0609843e987d51e25380e3b8876f09a536063d487ab1e2535fe21384649aab044c47f4d11884e3a6267bcfeb132d330686189848d7311ac35c8464994302341194c4d82961c0405b4c458d0a058a5dac58b12992e9e178905e972704440b3425197262e9c432825110b92e9e42b8b93a10209741298930956304dc1694aa797563e623adc75b11fd29d65538a7511a92a9e087811113c129d608988f694971cdc0688bfb182224fe1498bfe927324e482b88b49273043c08889468eb7098442f474d959a355c64982951a551cde0a68ba68e6b043c55346f1835a2ac2375c49502651ae609884308d63064c16946af82522b7234ac7430e991a06833886f0cff3fb44b841bb8376428c4b88251127104d627181348cef0c5c0cf46759756404c0544135897e04d22d7c107033d155617282df127d10be7418c5318920f5c62643e589ee0e8a1bfd0a7181d0d5e2078ee885a304dc16842ff94961a4215dc96904c6219a09ac511026909ce27b82fe84cb06342534135857604d413281b306ae4242132c135057609cc4b8890f04a2099449c4357877e3c42192c1a506760d5a15bc1b501d909ce15d81352146099605e81b5082a03b20ddd0a3121d059620a8320828b05247ef8ff6826b0aec25c84b7026a400c85d8555028a35520a1c10f028505360e4827317320a445e641458c5206cc1be908f007a02a40b68089214a3d7209ac6f1026a082410382bb097218a40a281b502ca25c412889390aa639941bf81b50c5205340dd80e5094d06ee5e984e707ae2f420b2c1450de204d41048207057612e412f90a30aa625a433a81651cca122c4b783c31c2e03945e9416585761bc409a82070412051412f86752062053670e80e517ad05163788135041207ec15d84b90c5e18a40a6897104a224e42a9897b028a311446283531cca252c306848b092226444c28ae90786045467d8ca117260a4c3ad82bd19810516317862903760aec0a6813512e2094449c80bd036a1bc40fd8207012e18dc317899904ca23140d2833b06ae1b5436c86c10d0629d40b2896303060514191819f04ce0afc15b895884cb053409a897104a224e415d80bd036a12f431b809d013e124c0b78985033e14f4237898c829b1bc409a820903f60aec25c825f2146154c4b48675029a311445d82651cca3444245849112de25ac57483c3022a2e4c0728cf684cb22ec19490a30aa625a40da84b712ea0d3c299875f12de05548528d7f01ca2ed20a6c62f0c52053482681bb89ca18420a6c2bb0de204d412f8675036a08240fd82070392053445d825f2146154c4b484b907ca0cd44af81bb01ca3e5c2998bb517e63d3c1e1832512dd06ee25c9093037635fc2f9826487cb0c8407285330e6d0c860da9022829b18f4851855312d202f425e86370a86027404f814d215614cc20285590e6a1b042d7896d0a7a0b5e0b7819e84cb13946c041bb8c5e18a41904135812e)))) (q (q (ReplayFast.packedGroup 6 0x5dc0bd8ab509ae2cd284cc5650936127484950978116009a849c439083542062ab8b10958f4204563849b093a424c5a8803907be0f741e88aa116de2d84290904b16da03dc21f841d0cb21b8c1ca84e120762b8a849d081158e0ef409e8a72a123126c24e80f70839422e0808026a10701541ce5081a102420c5b05081a1022d441e9908aa10742448418aa0a12342045a883e1211715ac5b75083811605dc8408b51009a02a2840c3df07a22a845b09077808a05dc7b742718ada09c282fc64b06f1045e2708116a0af00ac036504d86c616dc31c426b812a09aa823c011003e029281ece7503ed408e2de846aa0230c647fe500f8af209ea575c4df15d52ed65da8833108e16243fa4bb58af620c42c387ee8af716145da45778af615dc31c500b843a0492801c5710ade18e22d9c4f30b4d16c62d985b109a53dde2a284090abd06ae0d58f769e7f06ac05886450a8a102479f4e9b874a3a6c7f6c19907fd3fae0d5806b04ba3dde7bb80dc9fd3098c56e4fe18c9e423a7edc5070a1a177a7e8c40f074a40024d0c451072d14d62da846a883f137420f85670a6921e64d4887892f325e44b684b510d5086e10d8f0a90eb268443a4fcba056009c7a4805d049d3d3e0d58f4e9f8706ac0394fa9a132252a7cdc86912d6098c4c24f9992d6251c19589609f2f217c4a5826111fd29c64a08a71129d3e4e19c863f096240127aec529079114e628f85389e8f19342534f0d93c2273c44184b513b13a7627184c10a3e174c28a49218412393a42cc40510b2141449045598786151431e85330bae156439d86cf0e0e11f40c2c18507d92cae22481e0805b00b459544d789ae3a720afc25b02bd3c262938f5c9dcb05dc7844eb98a5e3ae2427c1a7109d36062db8d808d5f0b8c3574d7f8b7235fa73dc0311dc9393e26d8e7a8a0b19347b042d18b820b42032c50500c91b1e24f86c6867f03dc19f4c7398e631ae63583dd07c20f4c6324c5398a6393c1ee83e11891393e62783e31c15314e70e8e0f07be314a680c553071e34041224e0987a6382263bcf0d0886111465b4c6b98d60f541ef8e4e98d731ac1e88c769a03007c789400589ba00123aacd1d03c236e22c8c7551e8e111421b8d00800b00142c84f79882a03aa280c50103e1156e2ad8adc9427284c56e4f5d8a023fa239ec90505e224422adc73d0ab53d3e7bc8a138e7a284a78bc7551e8e10dc6ac46ab8d5601b26b1cccd19b210f466a4bad84162eb25fbcd6309be13846de4bed97da112421f8e2297db38442208e0c972f2fb45c88b97087a2e625f6cbed089210fc5fb4bed97e211045f64f118ace1642786cdbd088e32ba784c045089e3d7a0c4c00f031131161968c449cdf39bc72e84391cb139be21b84431cdd359602a80531ac922462bf88909d9300dc5c84eb989b23b9a750c3d307ba36da622c14704552066008801f01511c86390881895bb19141b8472185e21c82509c6450abd156e322855a941b04f466549bb8c8a156c39e8f788bf331142fc49b98c52129c1f9c48b061f14941f983c883072b740c1830e936f313c0688bd48567168422f41e580ae0792066c10f02520b8c1348147019a1abc30f82b30d7d23a6198833311d1213619b832b10991a1619e868482d3043c0b449ad854633fa4d4c9a9135a2812427c1a90342213a4d6c257136d21e6445889f04b221e24d5cabf1d6526961d284fa90f711c443d4891821610c243fc87f05ca0bac448487f929a0bc443f488d9f82325a1f2c05707c91de63c382590ef121d6446887493432694131825b13412236442825910fd21ee4d5888d10f526ae4d5825b04ae28324d5c9ab04c626e2446c88d04b2229a43ecea110fa284c12b89ba90fb21f44d64ea1915e21f44484dd5876613ec1804d8b8022007c051481990320b7c4024d738c6e16be08185ae882706d405f841301d934be322836c992f190c1b649f387b233c24e9cc97052a34ba472c57504f919de33b89d313e60cc44724cc78526331a650c4e10eb1292e02a89c9805e3ae24c0ce0519960a546ea48df86560cdc19c88de92cb06344b248dd8aea292a0b4c33713023f040b448d59ae608ec6c546778cee235419689c88cef0cdc19588dc848b14941e64087810e02140cf42438c6e090c12286768fef18dc3fb8ca11d410c4e083831304f1245e08089169d8f02440cf4e7183163f42525ca4b08bd380e08786849a2302fc03b84108fef149c118472185c61fda33fc2e30eed074e0e281c3038e3b1a0b2cfa9118904d60b281d30e4204d447e886f062e19fa4c0c1a5066e0db2390c9810e42124c68847219c06074c09a86290cfe30620a5c49f0296176c390496f92d20f0c4b74e039a2212446888eff0652074c462899912960684087848913221a160a485d702c61a1478b4d1183a63c32660c18d08d12a8e1c8838d02121f3245cc8b9116a0cb44a048b9866e0cac45c498b8b4239da4c0c1d3132d25960cc80ee819b0cc4066495d83160df23b4c76912d1254e0a383311e1124de1d2846483a718a47b081d29267147429c476984b224ca3b0c7691d311c8639087608d9739c419a81470d95241e12c88b28e0724d412c896a8d77250c12c892a87df147429d41d3826a23f42898135201e074c09a90671e0e41c477f832905aa124c1f781a1021e124424490770c36) (q (ReplayFast.packedGroup 6 0xf1e08084eb09e20eae4d98b5f07a22d321d4c633074e11a41fb89da85df18cc21a840300220e5c7aa8f85094e122c6c5818d126611ac1fb8c728203100c563840d02020ea417784a7031e18841d58a9f1ef90eae310840305de129c0c8818f031a04042448f550752103442c87810efe0eac1e386330d2a10a423443c78bca18e41fe85b9078e134a42cc62108060bbc080848909163e141d48ee9081623dc5028a3b030e186419d809904563f444d446218202100c17784891eaa127c310840305de129c0c8818d0202122c7aa83a9081a2b1c24f88590b6a14d449b84810c7224cc1d88ac7081a040454f8a3290b3226c2058a168c43286429fc40b11250bbe2018101091214fc324864d1dd2188424f8181091a21644fc8a1d14362864475853305de102c19d891d112626ec15d8259135d216629f86490c9a2b1c24f8a1710b214cc518858913b9216624f8ac70c9a192429f8101142e12342018ee910b2280451882ef136a248a177c62103020bbc4f74859893e2b1c32686490a7e040450b840b113612342018ee90c4206042c288cb13fe23cc15d833b10b2097c4dd4a17945e161451649b58a7e192432684031dd22b1c310849f0302102c44d82bb1196280451889b505e209642ad49b387a60f745a048cb8c42127c0c085850a6627fc4d988f304b20cec4dd489b9136161444c453f87520fee20183f98c52189c74d43ab8986131c1d583f8875304042068ac7093e12741d483fb0c5219343248a23148e290c205853311523c1423f90450912232c5b443fb8806127c24e8f550a7e040420184891eaa127485b8403094e063c080848b081a2b1c1fd8a1707fa152c29b8a33a15642cc5a043fb94660ec41fd48ab893a28f445543a982021034563849f093a100c52283a90b0a2904253848b031e289454f83fc94832b1c1d48585148a0404206849f093a19245128a411e0a2a7e5198a168753040424f849d075228e62448a148a7f28842058894875304042448101148a100c774840d158e187c0c381810c32127450183a90c9228d451c840b0a66227405f8f0507fe0f1c23f9045091a23d41d883b706762d3453785f90a7e39ea1d4c49d1dd2280c0c381810c323d547c2848b113a23d41d48a38948b0404563849d080618a47aa848b091242dc520c5c30b0a420451ec40b148928ce21a8397009a11fc22384391581285e221843908fe2d224f7c25f0ab5221e006888687f31a541fc83ff078e066481184d293b7064c0cc8a9f090d26c680f8468925304f452743a788ce11940cc863307fd040624d849d074e04044948a40923f28cc446c49d093629044468403123d2236201888c926f3d1c2da8cc082030e9c2018ee902022b1c30f849f0936060430c89b108d211940c68f4713b6124c49b89fd11de28a45158a2705e20cec2998f9f06d924de4d88101126d276e1d28fc8936304042018627094e06342338f851eaa16d41d38ee9074a127c24d8187030218644fe88ef112e28a451583a985e20cec8128fc106d90e9e2018101158e12443248f55094e06341d383a908d216d41d2849f093627ba1d3c49b093a22942058a3c8203126c24e8403074e26c45208491092a1924519842d11f63d54007801d020222940518111013229da4d8c49d074e126c494cac7080622343268a3f0b0a28cc48fcee91416127424d849311f60cec51e849f143e187c0c084a5081614cc4528fa304be3444494488d9dd2127424d8a0b1eaa3e1445288fb0676223433e86d30e56098c51e488d830e40921d3c403081a0e9c563849f093622341d2891f142e26c4515858b13b526c624d849f08062b1c20683a7111a0e943248f551361247e2018ac7081a0e9c48f888c9363225c2058a26923f127c1d2849b092623bc77489fd0c3e06042488a27145614cc1c1833b1f46225c12c825f13620aec48f488d9dd2127c24d83a9092622347a384a70922112c3138629078211ac28a819900ee0ffc4fe88ef112e289c1c18a2a911b124c774849f0936061c0c0818d031e06d423585350c6612441ff8a2b13fa28a4477889706760bc444690248753127c24d83a9031a063c23585350c660ffc4f7ca1708e628a21d4cf47094e189c314864908d63fb47e443a7898642ec2538627074e10ac1d486b8874f42ec25386291e8e1304774849f0936124429b83a71e6a0ea40cc813707fe27bc28589fd1456289c16f83050a662cc21d3c4c30982127c24d849d143e10cc1d3801d079e0fe285dc49f093612740c6818f1e6a287c1d3854f07fd3f2624f849b1f92285a236c19908d93e3e0aa8f8ea16f22742058a349f93127c24d8fc8a1670f4c5a650ab887a0f7c1e88449152a2aec2f4cee516b917962f285e909a5427e05f83fea133137484f508191561614454453f8dbe1c3422490a30a7e2da27e4ca290b0a28aa28dcfb31575020e24f849b0106146c1e24b359f9204ca385c4c10a751036273840c89ab2da47728ac2881b12e4563849f09aa138c5a683e107a62a3c5a0904b16924264387870d0e161cfc59a908108192cd606584b920962d2459a80a6a14b05dc7c644d589aa2b1a796c44f1e5903d622780f4a13f10f485544d5888613541ef83dd07a2427c85290ab872a3ca485150a58972138c54e8b5f20962da2851c49b093a159420d509f8076138c2748ade966b) (ReplayFast.packedGroup 6 0xf8c1f08de9077e2f1c1d98de507b6379c04d852d012a2b846f5813d197a3a341f3805508c60e74379869b0906414c6f7888d1eca35bc46c8d26813722941f18d870136365a0dec5652125026e45283e307c237a41d98de5077e2f1c02a802b01a2026c0368209027a349c77b8cbc813722941f183e11bd20efc5e383b31bca01543558d6f09fe034403e81bd070a00ac475828107b6379c32e86610d4e194c33388e30a3208fc079809b04720c240ac81f300c6017c0cf848502ad1aae068802b04061aac3a548eb87c622941f084a31bd122361408def111a3a5479d489b889a226a471c3db07c622946f38015012a07cc6c382390a31120e2948483079d0fd61358f4d0795023e04783f5079523660ff8e4e91a7118c6f248cd89063d72465c1f51e3a017c12648a5914a0f841dc904f198522ae1f384770791229609e83e1077a0ee45e4489b8ae6224e23f8430911b13942738dee91130a4c15282a91975209e41382910546378a413cce705163322409c1e7049d1a1e09486870d5d1d2e11d85188c43233446f88e911b1187e23f8b9e8c3318f4444461789d614ea2f2c45709e20e5a2ecc4df1d6d166e1a8837c8b2b00fc845422b8c7e05241154333852a34820c1c3330305152e327854a8aa30234763454f83fa07fc5dc44c1975a357a258cbed1ac512be2578c8318da0f7463e427181f209c2257c4af07be0f8c73644af9cba0f8472b44a58a12143c269446d886e110c6404429a012265a212c4c109721452210c4c5097a1452206c4c7097e14521e3c4cd097e14da1d5c4cb097a14da1a5ce990b510bfe16f895885030eac5a5828120822a341b08f1907b62cfa140c3ab161e0d841b1836515f60bfc497892d050224ac7f78269163d0a061e38b3306c60d944968361125e2acc1408b1f04d224aa140c36106c60d941af828120ba2d1c5a7834b0692110424b8934878f0d941b0892f06be24c4318862b06520cbc185893d163e417430843ab961e0d841b2835f07563e9417f8931125e0cac49543ab96660d841af860f06950bfe028823b15f50b762748fb28453011484640f781ee11042b2842083c70b7425584a903c608a216ec1cd05ba1a4425786a704510b7617f81cc83070b7413485ad0bb218ec2c381830e96171a0c1c6bd0d8a060a177c5b508c909b62cd859509a5061e1b285510c7106065bb8b8505262dca080c403078e123424581011dd20bbc30f849f030e060430c849d091209b44fd882711d909b608083ab09e20f1c2448397001a0bbc201826d094e18843138625099215cc1e689b084db0eac08084f1078e12241cb804300220034824845d07160bbc0c5818d0322129479a84b10bca09b4243857320f2134c2da851d0c710f1e08083ab09e2115c824839708ba010c1e3860b09610f1e1d5810109e2115c20186190302061c24d849f0c3e0bbc1cb804308ba412477489fd0b0628ac2128f4720f612c21d5c4031dd20bbc08085830c3e127c24d81870302186424e83c7143e27f42148a2b084a3d1c514846d020241ec20683aa88db3ba44fe85830926113474c88ef0c2e11b2206c2ef07923b74290840c88530bbc080860b07563b742064425836223bc0da8897067602642a743c7884a040427584b905de0f1c732840c884b100c24682ef0202127c24e8425098618840c684291e6a23b2214cf350806122c77482ef0202160c30f849f030e060430c849d13f628942148a38884b100c246848b1dd20bbc080861f093e061c0c08619093a109440989fb11da122441348138912204a413ca25142a160c2144813820215bc2b985710992100c24582ef126e11a40c984871cca41ec20644258806122c77482ef0202160c30f849f030e060430c849d0c4206c44468893103e209c3ca8813084a10a440d48938806127430c8181030e127c30f810105de22341c8848b0bca134c2448403093a18640c08187093e187c08082ef111a18840c88ee90b06167c326847f11260eac28e86390b6a28544fd84291449224e0d881b505de127c428840b11e1223631081b11dd2160c24584890b3e24dc50a89fb144a10a44764621894e3d1c30184890b3d1036310840d1699216601e90968c430f841ee8a8e896312c431083e11251188609e8a6e8a9f3f7c2fb42ef8a9e0bba236c33b0c410fee0d9837685df0fec08084e505de192442c85c308da0404446859e90b30bbc1fd849b093a193451f43fb87f60bba30bc2f105c627aa236c2ef0c9219342a7846d0c2d18862fb8f9d192d185e24e849b147e127424d8473123d153e24482ef0202180c32685a288db0bbc08085730c52189c20183a508da0ffa2a5c2f714f10bbe2a582ef0912124444642ef8a960bbc24e8a3508163d8444e454b8806129c0c6818f0c2d12c60808ac307c20f7453b9049156905560aa85ed06450ea6258836c85df0bbc24d81810c3212742018ee91f0a3d541d48a0b11f622944f2809902d30b940b443a985de122c45582ef0202160c30f81870302186424e83a911c63e4c46943a98b060ea419e833b13a110a619d83a885df100c7df82ee881b0f7c54e43a99fba3dea1d3c4e50b3d0bbe080840305de0ea42068573074a0e9a206c633086a0e9435c43a988060ea2177c40305de0ea61d283fe85df0404272810108060ea42b986331922152c2a782ef09a5))) (q (q (ReplayFast.packedGroup 6 0x1e6c3c081a102921f8c34342ab87160e341c7839106521e441d482ab021232442338a0b0c5a064c39284870996183422f87fd106220b435786c30d0612543cd81491ff5132e26784bd07160e442d0845f0ffa20c44168833176a1abc2eb863b0bee1d0c35f42ab8faa1e4415587d110620ea42828781034e133c25e85a71066132c1c5838f0d961e6c494848d081e20b441783ab103a14cc4fc83c31e5e0aa467c46cb90660e3c1c88159021e1b2c24c8f8f101d1f563c882ab0fa220c441583a909960e341c884950a0a1e6c3c0810f013230342318c068fa31e44155847110550aae012801320b20aaa0b1c1a50292058a155c2ab099e12f479b860d0f9317442d047b18bae18fc2fb47ad8f4e20ec08787ba8f170e341c88d2d08c634a2155c3a9099e12f43928f370b0618342d087ad09261c94155878b0f621eee1c68391198a118c65f47b1871e04fc3dd42ab8e4a3cdc267860d0b0600941c7839104fe3e3c155810f0f421f443d342ab8e4a3cdc26784bd0c1a16842c1838b071e0aac28983ab0f620ba421742ab86521f2480282e505551eb61d484cf004a0e3c1c887ad04fa09fc4998f8f107620d43e8c5d71f261f2678387c08f5b0ea43d684930f3d1eb6012801302b2043c08d8cb905d2144c3d643a987521c960bc87248f7730ec1ec8dd88f5716dc80d478b87160e341c888d31bd51dc6105866087530ea43c8878a87531e4419484cf004a12f41c783910b0618343b885a10fea1eac13e827f1f1e1fcc2eb87bb05aa0bdc3e0863f03520ea23ddca0b0fe20e343dd84630f92078469b813f191d1f261c5838d1c0e04fc67447bb87220e2c3dd8e0d027e33ba3ddc38f0722078461183d91aa11eae26784bd07160e3c1c885a114161fc43d584631bd6310c1ec8df48f570e2c1c6838f1be237941ec8c408f2310d4012838b00260e443c8907d0b211e4621a84cf097a1b323c5cf370fdd1dc622d84ca859b16dc1664767852e0772390c17b1d61108e24e849b08450dee1bd87208e6f272c46f4725804a004c08d459b8926169a265c025002641f2262c64f06f10ace10981f4842b13840e641e59d4e0e520d7c4f703c905c631686108037006c0d787c10a9a105477e401b835e1f0410a8725035a02f400d80210996131480981711eea08d41a18771047a0dda0b8c1ad0c6618a4317908f1ea60b0c0b88766842b02f426780250042132c262827d20261dc411a8f750c52423c7a9821502f63b020d7c7c10b3606bc39b82b28ee30d0c4fd4737899e12f424984950b4e0eac1c583910fba1f543e486fd8a6639ba16cc889104d0ace3b887a3142a1e5c2048791099e0ab4012827d003612f4262801305661bf40fa878b04c20b6439b8d5f1b5234541df854e8e6f1e2c25e80130dfa1e4401284c51e56046c0358ed70e6d0ace2678025097a0e2c00983911e0e0bec3d2811b08e61e6c24882b28f1f069c0358a4c835f166c0d787c08a970b140fa41af835e1eec2388aa2835f152c3928793100a06bc806454b8f6e1dc4795854b00d61eaa2a5c7ab05d212f40098541099e00943c787bb0fb20bdc2a58ba102f20d0c5c6827f05222f122cdc7c1142e166a3e2c4711299166e3b881a30f8a1f740ac84cf097a132c262838f072206dc32883171dfe166c4c783291f1e1edc70187d08f8b1dc404c87ab0f8a09843ea47c5942a1f1405887dd03461f5420485450c31285e0ac8771142a008400980a30922122c1c5838f07221f143e88a170f91286e25e84cb0a752576325834512ba3c7a380cf830e021ca250bc3c3013231d421b8c64942b154c1c6838f01921002505c5b5192128061c6838f0a861514200881c8fc70e341c780af01621f8a4fec0c91d0d27ee7408f528fc7207474387e293f3306c6a6425d9176097442449cb8676188246fc62111be272a4facd4f1c220a7467949ef99ca35141548e4093d727ac152882693d727ac64c828f190d27ae14682a71a6127962bb843093b7223463949d193a2307c01a8d4893a300cc01d8c64937706d47a3451f8a3a147c31c49b3936606ea452c8a506f926d6270908693673da44d8c1350ab126be04c81449117097c44549a99e26134c291824c926f053c0d6819f01da027409749338b6e4072495cfe5048a24aa498c4b920e524be80883750c7124b61eb8e1692573a3412549298c9a3e12493c5b51319248e14e84450cc121ee43d887c923f21f42398878923b25cc83f899691ef227c47b89269237246c66d844319cd246e22284471c6123ee7f28e8c91ef097450248f384c2098c48d48f1867a27d2477c5b50b820c0a113c64b044d23ae70684391c21238e22284431a05236622d90a68d57148c35548a5831e093a446c0bf01720f323a5cad301510cfe21d833e8e130c2c49746ab8e1208c4046824e8d4f2b4c7e54667840e198627090548ca7373c2218db88ab302f412745198b6a11a21c2c4050ab10d2e2058ff486131704558423f9b3e0a4465b41f388fe224204dc8a507c608fc6938d970136136c45283e303e62f1c0688759028235bc10b8dd6847f026c45283e3047e08746eb423f87c622940f98141178d07ce1f183e1114a0efc6f441bd86963d2a04dc3e307c222946f483db1bce0efc1d98bc71bca015404d852d012a3a341358ae107ce11dc6f58463073a1bbc32c81bd114a) (ReplayFast.packedGroup 6 0x68c2058618804b1ecc3ad81c31fca0714815824909a212fc68083ab1b1602b42a18011072e009424583c718d61f4c3c6876f026a3bac3ed4025802212fc1cb87b30eb6070c7f2902b09a234041d58d8b004610c41d48c730f9e126c00884bf072e1ecc3ad81c31fca0714815862f049206542688d01038e0c9c1d58d8b0c66074c0cc80ad0a86131c201846900c20fec012841900fa0f0c3fc877b101a1e541ad812d0346051c74b874880fb07040e181c513a2371463a8d911aa235f472f807d03f6015c0f140259b161e643bf87fb103602640d1812d00490fee408879d106e207c2ed83c30e010eae25f801109260e5c2468495078e411c3e187cf026a0f0c1bd43a9897e133429d4391872210dc21d8ccc872333542228e0c871f13fc10c8f24871b00247ed438b82ee022c7c643859cfa36d21c1c29315d50e0619a89d686f730cc6db83e31b8d0aae47b88f31116216a0dfc1a906d50616271853682ff153c260414b9e2a0fec05141279e5e31e472883db18d902ce1ac86410165048e178810983523fa2059c54502950086325908e80370ba4179894c80271c1c3678405078606147c04009821202cc09180090042004c09380a302b2006a093c38b071a10540df83c08213002401080130c9a049c2498108824f02cc09180090042004c28280a302b205fa059c009099e12f41c583911416049c0bb8493092a167c2c880b2837f01dc21041278a9a0022091c0090042004c1bd80a882133d8405140b591d6110c21b8e228013002425e80130a8100260048a1b07160e341c88109016a049c1ed81bf18d104261c683910212048c1ec8c7f08c631c20dfc46318c5049e1c5838d071e0e4434340b587c60f5c05a410987160e341c88e5908c6391a05ac38d071e0e44637846318e900960a483c315261b1a00dc47108de0aaa004c7cd0012006c6488627071a0e44233818d094e100c319838f033210040c9862d090e17dc1ad85ab141600947b080b309261e843cb87a30f4e1db424d83c30c7a15142eb80b10e5a1c1c7c140b3871a3244319838f0722119c0cc8401032618b4243882d103a20bc1c28832804b0eac26784bd07160e4421a84730b3e211c37e88448037125424880b30f3500263e68c910c4e0e341c88467031a129c2018633071e066420081930c5a121c2fb835b024e05640d080b300121244416881d105e05241e18a010d8e3d84058878080131f340ac802501663244313838d0722119c0c684a703260e3c3168487024e17dc5058109016a0024420883d1ec21e140af838300361f9a05ac38d192218cc1c7839108ce06642008627104620a47b0877d02be0e0c00d87e080130684201835b082a0022059c38d0722119c0c9838f192218b4243843509961262004c38b071e0f0c4e8814909360e0400487230e4e1c1436d868b0a9202c43b987890cfe1aba004c149037e1ca423c861d01f22bc43638717016602d400442ab9062124c3d240b786763fec7e09004804b02dc01282ab0f3e0dee2498495099e12f441585a710760e2c1c8883907561bf21b8ce3f086e38c2155c025055605fa091c38d071e0e44091417f871a0e3c1c8846f08e21e6c418848d12521254416840f106620bc1d5817f10390aae1c6838f0722124c24884890f421e9c23887a50a0a0dec20787a307561e5c0bfc5330786048e73384631cc100960128471004a02dc091883b092211cc415412387160e3c2f781230f060eac20a8c72824720e40af838300361f92012c0b70f9a0aac0bf8371004a1f0419b87b6804b0564267802500263c0c1d4812308fa09f417b846f106111f63dd82a30f150ea64a6846f08f90dc60bf8159016e0aac21a849106e2006c3e08f030ca20ea419e847d0fd23bd4422815f0f1111f60ac84cf004a004c17b811b04fa1eec0ae868e8753133c0128013108e0bdc3fa811b04fa1eb20bfc2ab02fe11f41d4468f87160e44347846318460784634468f87160e3463181e118391a1e72684631c8511f61ec838b071a0e4471684631c4d0ea61c6839118b2118c62f4161813205821bdc38b071a0f042898f2a86e30cec3ee417f871a0e3c1c88e3308c638da05bc2ab071a0e440848c9108ce282c313818d06f61a1c505838d0722119c0cc838f192218cc2008825032618b4243883f0b56049c2fb82b90d7a1b4436187070d9e063431384a70752100c42380b70bae0f0c3f4847d003605fc7b083670c7e24741b84687855632442d5838d07220424505862708ce06341bd81270bee0ae4360835b03320e3c3198401032618b4243802500260ea4343868f093204840be468f89261e843cb87a70936175c31d868f0a8a1e8a1d4c49107511a1e6488627071a0e44233818d094e100c2d5810914160dec09385f705721af436886c30e0e1b3c0cc8633032618b41c6838f08020e4424386af0d0e1afc1928eff0f811afe41480b710811abe00d83250fb91a1e3f587e10fce0f0c74945f7871a0e4464886271416042440284730ffa3d84249849110021ddc3c988090706057c00d87de86f70b541bd43a98752132e1c6839108ce06641c78c910c6610040c9862d090e189c5058025002611cc41f8825092a3d8408e87a50f12044404c83c318110ea61c6839108ce064c1c78c910c5a121c0cc8627141604243fe8831105a0d6c24d84951ec2)) (q (ReplayFast.packedGroup 6 0x2bc208dc03f02350d2e2318ebc868f137c1498f10863f0a5420f42cd899212ec29d425393a60aa46634237801a3afa0f1c03d1fa5075631f809902d106ae27481d482630874785412d88a61aca03ec5b90262119a034c4e50ba228da008c0110f69008e60b8c55052630ea00fc2a91971006631e8533069500463b78069063e00444018019068e103200cc0690022210c11b8025015e04b400f881705ca19140f1830703f2008c20581aa802308dc034812d038e070c008801900fa0c24180407d825a08dc00f807d08e220da03ec40b081e12fa00cc2eb03c5004618f8237025a006400887b905d6078c17a8079059a01f211bc31f004a08dc12d82530ffe1ebc1a3c2f51e0d0c7e012831f075e0ab4034812d208e0ea404c878d01420d1c1a18418897f071c0e083fb9b36373c1498d1c875f0ab4034812d046e27b418081e28753071c0e080ab982630ac1498c3880d302ac11b812d003e006400880690a2601e2034c07d00d6008e05081c7004607040e1801100d23484689829520b23212034c3e700d2416411f406980d20a4c15484df1aba32a408d812102ea10d461580d31b3607344da86911b2e195433883af1b3101f60e381c100f90b3603587a881570064008851300f20fec096801f014200940e081c3059a094c2f881e306e60ea420780aa8753100c7a342cd8a261ea20f1c1c70382057e6d68d150526364a096c025025a0c7c3b7412d8e421c8c0af802509a2071c25f81c30b421ea40f182cd025a1ffc3ba88070a8e02bc31e83a88e4712fc26887210a261682390c60d014113362998a1282bf100c26884bf02be169424885a082bf028477489290c1a0d4a096c02503863f5a03ecb9d1fe62eda00fc12d00fa057c00f43c78ba23dca0afc407104104b63c3807d80fa007e1e3815f003e13343c683cd208e1c8409643c782be02841e383470f190f1e3e1876f004a02bc3e9825b0a8e028419487bf0c8a3d3c7c58fc30db21c1c1ed8f7082bf1dbc1e387d3004a057c3ed43c78fa60f1c0d18025015e096c04c80db0cd619f43da87bd12a612443e34705996e32a41498c84878f00943e983c70ede02bc05083290fb60d143df80991f150f1e3e9802502be1dba096c12d078e1f6c38287b48e4312fc008871389260e5a382c1270926162c3e3470189ca169a37ec50d0a0e134a067c099019d08ce04a852d04651b6e6a382951a49031e06380268d97401c07441d5843a0752363c4e508aa15cc2e885a48d87115481745b988ca13ec2dc827c8d7f399425c8f671dba123c5a146bd89da3b2a009c54500251abe31e85331fed1a8e35181ae874713dc02b823b07461c4c1394009801226a2353c009126d1a560048fe68b2b00242ca44a580121292136c00904d91a3e00488588d1b00247e5414f8012053a2d8c0090b611a2e00486948d0f0024789467f80121ce2321c0091de1186600487648bbf00242ef412f801204ba29ec0090a7901be004806e804f002401344d38012134a2fac5450a6618f42eb80130eba17d203ac00900ea1a9c07643338666344a1c1c567070517de22281e08be30b8417487ec832f065c31c435d89760d722edc03d0e4117661b387368b3f0ca44f5422b867608aa2a7c1fb0a9d045e01d8116865b098c79f424384860cb210ac03b042900ce01985d88b370224808410182022af22b0c1011629156e0808b448a9b0404535454982022bba29bc1011641133e0808b2e8997040457f44c782022b6a260c101152d12f60808b64893304045ad448782022d8a23ec10116cd104e0808b5486d7002411c80251e91033619880cc86bb130c46e4169835205a2196c5270fed095e19588e8840b05fc6828d15040a2e720f1c4d1097e1f22050c0a1092a078a11bc025046e095c12d8814846f1de401241d39bda026c61f40a18f1a02843b7881908261f0c0e381c503c63cf43de80250fa6122c2028c4d0f9d028677f832d08fa028409487b881431efc0a3832d004a095c0e981a3015e032c1ae81c7003e070c00880a10f72026461e8c2915160abc11b432d8f7e074c0d181c703860c241b58487065a12743e5448782561f2a23ec1e3038e071479e87bc86d7078c0e381c51e7a051c3de432d804a095c057835d038e070c32d86d11f860dac32182d5059a1f5a0e9ceff03a60cb43df41d3838e07140f18f3d1dfe074c40544798f7e09643e9431f84b61f4a15ac6d906d508de11b836a83c73bfc0e381c5090e1f6c15a81e306760c7c0a8878c856b121c3ed82b50932134425f87b50b4211e423e44998f6a0ce423c85d108f90ad624387db0c7e00941ae81c7038606a425e82cd0f721f4c16f854704b22b7424c855b1abe2c2c6c986d10be20ad434644bd8f6a13440e381c1097e262a24cc0250386071446a8da088fb00940e181c508f911e623c8025038e07040e181c51cfa0a4c687823b1a11121e77f87be88fb36d46bb823b1b1911e601281c7038607146c28d95047635b2210c1011671078e0f187be87f7071c0e183fa88331ee43ed87b50fae060c3de43fb85ee0b321d5c1ff17750ea62b0873b0cda1e3a197c0b10355078e19787bc83a71e3419687bc825b134425f859a80fb1014205877a80c30bb47f54025838a070c3d98249205602b42a18fe50eb6134425f8d010756009424887d30f1a1dbc09a87db0132) (ReplayFast.packedGroup 6 0x33aa1e4c75b07911e9e57084c9112509ee4a182ed11fd041e47285750207041c08187df04f51e2600d8b088c33186468a8cab055236b23c0c75b079d1dfe7698f768b4f0a8c1488d9486f71f941bd45299a2e26d46d742fd8c1604ca0c2c5250a52174c212411b877a06141db811b10160bf44108fe1084a1e2217ec11b10163ba47b4411b9d9a046a128c5750b4d09166d18445195508de68a8cab0522364a0c2cee90efe26ec3bf82fd0b6e0d8c08d82370c9a1d6c12283cf04a2122c1de8185101509461db900104a11dfe77483068eb714943d3468d826a3dd40dd40438086179230cc781190a0a7c65b4535854e348215bc77f1965061e0c390508237046c15b8ee9017a06ec4118b35023510b6324813285571f4468b411b82361b6c021875b046e1a3208dc6db076e1d6c08d8ee904a20044639882709c63d1c283818d031e14d400484c9030a1864248848b055610b42c84827904a31ca36dc3bd0db51c5665982a91b9d046e3ad87150926046a412c4251f691f0630587c08e0b08fc3824823904a209c4118c36904f0f841e98c32904b30d46e183db1b99208e1ea8dc6904304d40dd8f750f3f40043cf481b9b46345440d81e08f13276c3c44155925605523f2c7e51f7a30da3f2c3d70fc9120e20783ca848b091424186388fcb0f6c61842e185c21f92346c1350d1a23f2170c2ed05c2254240fc98d08de26120aac26b02aa418a40ecdb5195a11246d7472589861c9240dcf6b1b590ea66b38dbf1b360ea46e5451d8a3a3ed2345c68b07fd205e343824e8e1712dc385475b801e3c9a34acdbd1b920f6461c457d9b4e30b41ec8da2866b22d44a78335128100263ad800886bb40ac34a431f88920c7a18ac4c906b9054e2be8314818303040a9481588123dc23adc75b002112e623f844b09720f3c00e84bb08611f8e0ec87e28a3b147474e48119956368c68a85d51b591ed674480648db71ed436d8dc307b230d2407c2a3054a336239ec03d16d601e200dc01b0e79123e24783dd1259123e70c83d11c39117e6b48dc106963742219c45f091e10ca406cdbd1a320aa4657477b8ef6409a342c1a10d09202e4058c371eda30d2405c80b1b720f8c6e6480b87c20f7c6dd4809900a36a2403c2eb140d20166d583dd1b45200e58b880187c62a0a3ffcbd107c62f5a3fecda91b460f7c61647fb9f82059a2e3c63b0b0e171a1c0c3811389095e12b88f08ff31fe45bf83d717051fe61f183d917e51fde08289e48feb2e9c6a044d389a618e23f9c1d900a201747388e748677253c19d89428fd7259c538423f821a08fa1f5c7eb07d625d23f8cd7304f1153e0bf8d151742080c68343ab9a2e0eac6b0417f82fe153c1048207175d0c5618a827a8127024c1e5409d813a027c01347ef86a636823f6d0031ee50cee19d88b48fd70ce419b88c88fd338ec62e83e31c55110622484411c591f9e1ee83e118ad1f9648282df12011f8e0288f2283fb34746dc8cb31b52248c68e8d6703fa36a23f0cd191b7a0a4c6cb47df86c2067a3eec75317791f6e6d48da707a2368a3ecce8b020a117a3ebc44321090f361e68c728fab316c1ed8e7e8fa332b41548db48f9f16d409c47b58db60f7c1e88c328f2704fc0a08b888ef71e4c3bd829f19fd1ebe3da87ae8f9b0664748824e8f970c4413d84c915090b4e2dd82d28f87088c56a81d68bd71f0c11145e78bd6179c37e47c989f23b5a3e3c0711efd1ede0ba87ba89bb13742708eb91ab50c9e19385e70f6d1f0e27f903c846314ac11847c189d641d23dfc08701511a16087868484630c6411841918322067407447bd9cea07ba304d06904f9039e300860881c3039c070819e852b34f46918295191119fe1b9867e829f027c0a746478c8e41323ddc1891d6516f679181f480fb3b0c03e44d39f7616f42694235899208d23dcc2a112991ede2f584d28f6b3c3c09f8b708f67011c7dc46098c1218e23d7cf0f16f11eb64f98cf88b7f301460783d7181116ee2df85bb09a51e9e29486388f4b067c7dd81388bff17fc30386388f3b05043ce47a389d2075a3d0c3ef049d1e7e7468c728a97140c2a5479d827e2e3a3cdca0d179d04be0ec8051033e04bc81e47998c8e18420a7c1f5029e04bc0cf42d782e60b5a3cbc6e500591e5610b8f3a8f271dec64947919c0a0aa4665477381fe1dca3bac7751c791e2e80184d28f1306cc07647878542351a3c2c08701490cce07f8026847f08fc19947838f060444089884a8f07220c08788528d771aec4a54781853a0a84690477f853a34723bec10302711dee14e82a11aad08fe154823e8ef304d412786808eef11642258cd48b63136c26f8d0284db09b42d84775855233823b9c57904f917862f081568edf0a8c1528cb68edb138c82246db986236e41ea8db685b3392c7508dc707a236ea116c2d90db6322a0a9c22d02a63e9c126457f821615fc112476589e226823a4c4dd1eb51ce622d88d68e6f00fc747467f86be0b141618ec7125d050e0d282e5028517561548b2a8a73138c33f85388b6316c42ea472d806a3aea393c05d04323e1a392c4bb0a291c8e26185a48e4307fc0e6467188b2429a2f8c437136916e6068885c8b1b144c0924547822621e225fc2091369107e0058fe2883317bc2c64271855e0a1413842b389fe0aca1d7c4fd07590ea6231834b20b6))))) (q (q (q (ReplayFast.packedGroup 6 0xcce22d8e82844f0d1411341ad838e0cca0a7c1ad029d04be0e1812e8e6725d483089988dd70a6c43b8e7684b724f4439825b133116662cc8919001116a6459825b11891506838894a859b026443442cb826a092c340427f827e05045ca426784ce1bac413811e84cf209477f85a90d6a209c42288270b5213bc29d8541001e09bc37582cd0e6608742778541001e09bc1668133101e099c16587a11f5a09fa399c9c3060209f44c087331e623e6445c858910810b2e0f382cb03321e82407c1e70d0220ea2d4c80f104e16a44a68473128d16a62768827072e003c29d82cd026601d414d827d0c9216a2407c80f104e21167d48c77128d209e2488132901f01d414d8301026619242d48fb48f2323ec119428f851e344a168c1e705a11e1e343824c854f209c70f426784ce20ea14dc2a7108a0a6c3c38c8a85370a6c14c8c98854f1e444078d3d054e3222133c83d04cd20fe79d817e907720fc41d4845853a0a5c14f8ce6908702644684841954a336241fc83f196e0a646da483f85360a84656483d85d621f22a3c2f1119d099e43e88790a8e099a41dcda11b5a0a9c65542798b5e09e2345c68b1ab210ec64c45a986c60b0428f405f8b5227f402f4837906e11c441cc8390816101c5164839915e101444c4837906e102c2038a20906f229c2028894906b04f45df47f18876111c71f426588961194233862704c908f61108070844b0894261823c8187030c1ff47d999b60aa4718473d80222afc34746b180ee01c2310cbf105262f1a1d0c4a9074219722ddcd211ad607fc5e1453f8a7e227c2038a18864311cc19040d3973a034c60942778b7609dc3588f1e8beb1cf4151828b198517662c385f4848f41ac80782470fe10dae1b58248886710ac2c843718fb210ca08dc11b06e1158e21a811f123514062b184a6880300c401c8b8687030af4835428d851a169c68940fd9d6603864d580fb01fa038218ec9cf13e20cc4470425792620b4c1804197857e0b0418e8197033d02ce2d680b2818f0a346494065818e18842ec825680bf01940f7850100be1002063c5d907021882061c0c3018d0d1e0ed84df03a22b241a344d389a611a2419cdf907b2311a418c2a3054a33ca417cd3f1bbe0a4c718431d833e0c74174473798060f6466f4205840a23e2269c62d0c6618d42694103820609f2393c7370e4d20b603a8ec30b211cde39b8d57054e324a3dec94d05e227322f0c1f10fc6178c0ec805103e207bc3de87e3002a005c2f0482b85b60bac4ad482987ba0f4c71448279c1610f470d482397b6034462b481b807200c45c745df8bbe1842408c2df116d1e4e7158e3507ae38ea0aac09502a91e263ff8b788c8f22ec04c88648afb2f641548b8c8a630e5c00789e489fb314c76e82e0891f349c1448d4e884b375c69a82931c210fbe239894c85c3123c7078e091c15006e00d82e1084a14147838f690ad61dd2170c4250a0a006c7838f6909c600443c481331d9a0fbc1c6864705c215f2212c8250035055e00b8156845340fc487401b84520ee4774801b0a0a3da48278774803708a41dc8ee907623c2c41189b302fe243c00d817f1b562ee46d48d150a62359420589c8861b2f5409e8cd284533c1c114850504f63c1c7b48dab1b4613f4207805b07ae029c6d3848d1db908a6783801b084a13a42728229082a3da44088793061a016a114cf0709fa06d40758eef01de06ec05c881104521e4a27ecf6910111096783801b084a145479d84fd13660f046d58da3081e016c1eb8e651b4d1e4e6d08e7910351e26282854e8eeb1e4c4ea454f8dd6029a102c47111e9080673c87750f1236d20bfc2050a9e05fc10040d581aa26dc6d4482389ce3cea410c4ff1195055e00a81571ce9205e018803917192016221844519b11bf637e85278a4e14ac74a47b58f6a3d2a37acf770dea2a623f2ce751f0d17262e785c90c86400c38045039d3216a423284670a062e6a3e8c2891a251e463c88d328f130a7c68b42e98b5e09fa13dc27b05d234323bace791b411d2e1ef8e2e8e7b37841488ce08e6f0a944d647278eea350a353c89d08e2228229fc4050a7d1a2e21c84471929167e61f829318d913e672e82931bd91036641890b18490c862378a4285c70b8c238846f140d0b8e5078473140508b62238e6a83fb300c1ea8cde83c7078c152828b1bdd078e6a7828f1a4d046e22184391c5901d62cf822c80e3046c03a8071077e3d1a038c11b00e201d6071873c80e313e403a87251ee6046c39e8071077e10947da84f903c6103476f83bd007a0c8439b81fd1dd226ca0fec68b060618640fe82e310091a2e35380a901160b620f1c19501be078a190c11b077e13e4206803d00ba0e3c3938079017a1a9c190874a89f30d7c1b2836303761e2203ac11b0fa2037c03a83bf081a1c9421283b7077a20842728515102e1a2c73285a10fca3be432585fd09f1208608d83bf0fa2037c0388075081a0ef401e87d9004e1a3c5d58ee90fcb06ec183801b0fb51e26182878880eb046c1df83bd007a40b402e8f3b0e4e01e427280bd0fb20c8403a47df936206ea39bc0df01c61cda3e9c2a303b90bce25b8f5685c72534179894d05c6245229ac53519091ea601287a904aa1f4a39bce8b0e6e05d4050809c8fa31cf408dc3bf02351eb674581208b7f16fc3d683db07c6) (q (ReplayFast.packedGroup 6 0x15482b40fd86d203f46cf837902ea37ca1fcc2991a62082401784db039a272434c80d70dca37ec1dc8def136a0fe421a90a7199105d602a82991a62082401781751bde0ee46fd80d7139201b425484db0cba37fc32a86bd073e0fa46fc4175853234c410484e1042a272434c80cb0dca029c1fc817519910de607e83b3076237ec6f783dd1d4a37fa07ec29901fa01d46648379027a2f321fcc2991a620e86270802c86f30a6469883bd0bee37ba07ec0fd06d32f34096c21900e103f607e8dff1b3e04b46f782991a62367c10489b5066b10d4574412d853234c4104802f077204b46fd83b11bfa035c6f982cf88c601544e483a100d903f607e904f1bdd0a6614c87a3188d0a6604b86b51bde0a641f188331bfe13bc2908ab68533402c6ee8de305320ddc26283791e2a417c0c5818d0c4e189419182cf10560cd214ccd9f1bc6402c6ee836912860a6416e8cc882ab05546fc43a5a0ae01546f940fd9646026c1ee8c4701fa37ea197c21d1dc50cb61de8dee85570aac3b78534861339d43b142ed8f0200744f2425f84be0b94403425f929a0bc44e741718c4e05c212ec0a10f3108d635c8432832f20c42cd4165846a13cc3c5407780ee027a081c1970205048e28083a481bb1d8418440db829211ea057d04d0f9d0186289881c80330064460847100c2144c4634061815e2124458806b00c222ec17688c504ba212445d864508160cbc03888bd081e2efa057c0191182141423888c680c30184463801908e22302030c06106ae22f2030c1b7201a22c446280610a0a2122030c1a704c201ac058840901ba19a433686ff0e7620541e188c30916232431e85331eed0066057878d01b6231c32685b5118a14141d28849117a02c4204801906ca18e41c688c90c7a01840db900d11620594299877f0f1d0186462878d01b6231c057864d0b6a00641b28639071a232431e850510920e9445e84090162069c45d812300c222c46c088110661006646280db118e141442480af074a22f420480b1116616a400c88d31175006605783a5117a141442485b50c9a1e341af8639071a2324299863d00321bd439d83990026119424088c281b7231412f88bb015e0e9445e832d01b50e9620783a507f23efc1ff40db85e206a42a2833101b623247c888488663151420284cc865b2314091825f9dd2103c45e88b508e622fc2488489119217644614123918a22ec198826304be212415d88b0815f0cb40578473117d036e05881a7080a036a057c0af0922232206dc2f10246284c36c866d0e0e42d406d40af815e22f43148f611092101c19688c50c8204d42a185330abe1cec009848911850cb646388c5065a22f4057c501015d0cb628988b10a0a212403581a7026a150c20480b11cb60cb4334866d11761bfc39d8ee907da15741df83b9014e0f5c27d40af8aa622cc46288c1081e234423888c70a0a3ba442488bb015e234e32280610a2622c2468c629118a102c7b088488a03103c1d286290a01232e289801a903b01c400d47d98a42185a3e3cf8900e203aa3ddc07101dd03f60bb80fc8efb429c77f4727892a42f2365c45b023d18be1af90150b46027a17fc045007e3de2158c44f14ad096617f825905611826082889a8bf718e4160900e84bb097445841f1858a07c20b0c1a302c10fae16283ea817702ec365409f813e3de22efcc39090b0f8c6de409f813e10460bb87ba84eb043c198409f8a263de420a8b35082206d420a87c7057602fc28585110142085c10e85df090a027c246809d09263b741cb82d91dfe232c18086bb00ea3eac13a810b0fd63cca242c4110a22142c2ef81b5082a259477f8217043a1efc02485fb067620746568d171b6a0aa424245df814219242ef45fb9dfe0aec20a833b0d761c9c4f783dd0b3510467bc841106ea3d82208cf91213902fe0da80bf0821166e3ec8d3e848712dc25d8608846308c41218638857f112c1cb4091857e02422bdc309026e0246048819e80fb01f43be453d8c5e166c7ba43718bf625c216bc2d70a7a0dc2198c57b1175056e45c833102b5233e5bb809b1795232e09a896b130a156412c89348eb71d6c44648b793c214cc4f147258e4a3dca453c2111dbd0c46314862f0c2109e618882789127178c3fcc6490c211c8e4fc82090e050eb6184901707591c0e3fc88928af7241c46244dd8af63eac4a7431b8e062612129c2531bfe356c1488d0285d313747734235896e1c8a048c091063608d417443eb9e1218e219dc3eb0675121668b8daf07561982054c0470151024e24280928663257c19888ba868f0a4c1a34799871a1e623eac581024e0a944fc45818faa160244fc4df13911f9e5e58ba905262fe23eec2bd1e3917d67348d53052637da063c5f51a56031c6a1474b8fce1d2a3a9c7dd0ea62e940fd8bb28e971d2c630489397de2fa427dc3db16f901f627d807c9117144c42cc7c110b122261458ca8902704d4409868090bb079c7f2482f90ba21c20f1c1e3105d21e6099860b10f121f609a868106ca18e243cc85b0a26216642c813290bb24ec4cb45a7995a169c68b485ba072147242cc60f04cd214e8608984909736e42228cb2908f194c3aa48459c220a4c6eb48418ba23d6241dcd1d1b620a8c65945478a8e25321d7c3af07811cde39b8cda901f0a1470047a19ffe0a6a39ecef30e79) (ReplayFast.packedGroup 6 0xee404f8ccb19b632b417e891b033506fe0ba8ce1037e337c1e8834b19b506fe0ba8cad0a421af466d809f1996412c30b8ce300ae10f40cdc19b0cce40ec645419ba0760a6a0bacc0302ea33840fe83df0d7a336a0bacecd07721cda04fc05110f21ac4099860b013e05d4656419185ca043c3fd81be82770b3400c407b941214cc502405180a20ee452840518276014458684cd161a025c208819b00f62c7427982591649014602881d906c218dc11786ab0502066c15784c3050612e40c842af9506104403d84fb15510a06140809707b206442618ecd162508be1b08365055e025c208822f033601ec141c05106c20d8c279830b15ea0a0c583430b89e60c2c57b825915f10c2e028836106ca249411d870916350abe140836506be1404401428386162c241578283137904ee27b84d106ca0d7c09d807b012e14060c88680827713dc26684f309ee134404b819b159604ec5568259155504ee280813b04b22972280c13d14bd09661af836500a20d8c157825912a113de2688aa909ee01ec27dc4f315962c2409d8a5a89ef0a0404b84f7100513ce10e903889a310442688a8309e62c5c27bc28107b22c4c307876c89e70a0426884111001134620884cd8322130e318862b0c6a0d7c43e41918d62064225cc41100f50e1e228866e8407015427b8203070d0b5e0b9808b08fe412c119808f09920b5a051c0471dba022c05f80a28883110479940798d6201e2176c47f061e0bb20fec1fd19c105d67db8175026512de10e84e908f51206221872c88f71c2c28a44658aea1b321cbc4b908960e5c006800f0f4d10c626d871703a31a6c0e840e182ee038439c433f81123aa210ac4db042a06e207bc0f70e2e1a6c0dc42158d2e1cc434c82a90aca0cfc10a43ed88b2047a1f4ca550ee506760ce875a83eb0e4c16c41ef83ea130c0e184b70f0e07ba12bca3704ad053e0e1814e874b13942e4439f83f220fa1b4c5251a1509de2688276848f41b4123428d86520a320b0c0b102920f0c0b0867b0dfe1c7c1f6861d0e5104c62488fd480ef07e40924057826233cc03b8d0300ae0f8c608405780ae2e641cf8c99074a08741b443a580ae2e641cf8edf19310e7e65b80771a0604c46798ac507ba082467f83e3136a30441eb84350b2233ec119d04b08fe1324047843115a2041203bc07700ae08cc00d407780ee2b1428e4077958a01dc43c41759df21a32098c47b074a119402b8b99076233d402a83b919fe32dc06b8131193200bc0ba806d0952197432a839f07d23b3467d447b874a11941d88cf5077233fc02b8b99196e11ec0988c9888f701542d88174874b015c1d2446580ae2e644478c99041232da229c055039d10ce2e9801a822f07e4038405780ae2b2c64c405780e20ef467983bf19fe07e410c8cb71946045c34886550d3a10cc1db8cf500ae13dc397838719f63a346534433877a33cc65b82191946045c348869d03f23f942198d0308a630447fc8ca7047609cc1db8cf488a70ef467983bf07be33fa219c3bd19e60efc1ee8cfe87f300f484a4379850a03f2119cac5046633fc1df8378846708cc6518219042e0e965cc836982823362119c1f904660ec41b483bd19ea1bcc5cc814100ae199466c821d196e326406b802f00d908ce67983a519ea015c119865d0d220fe45cc821f196e045c64c43f983f200c403680d7196d08ce27b805703f2195434e872f04e633ec11c8233194e0e1c65b43a5958a0edc1bccb990282336404f887886d31af41d88cfb0e5e33d21a5c8271fa90cd605e87ba860b012484a42c5813e0c1a0f8c2c50a9607c418290071d810cb6819809e820715e408142998e961fa20f8c62d0c4e1f8c0f842158aca267a0ffc4490e91073e10489c882ab137c017829f0416073a07ec155019603f46f7834b076237ca0aac34b06d237ca07ec2991a6203f46b881551bf60cb45e683df188e138402981ff042a0cd4370434b81fa35c41968bcd00a60a6469881ff005e08540aa8dfb074a37bc273837900da197432f86550d261cbc1a58df91bfa114c3598f671bfe393c6234379865a2f340aa83791bf50e961968bcd02aa37ec07e8d7100a60a6469881ff09c205d46cf4369842a0ec41b48dee86f3035c6cf432d865a0854358836982aa37ec1e883df1bf20e2c6234215999208541b48bcd077a11146f74369827a332210acd9f01fa35c414c8d3103f608544da8dee842b0ec414c8d31199200dc0aa8dfb01fa35c46f984f700ae367c0fd89b51bde0da426d8dff077a2f3406b806d0cba195434e872f070e37e410a8d8886d30a6469881551bf637cc6cf80fd1ae207ec4da8def00ae05d41de8bcc82eb035c4e441559b3e03f46b882991a620554348817482ab055414c8d3101fa0da46b84175822e05d20aac155077e2f320aac0fd1ae20ee46f7823b1b120de46ff805307ae0fe40aa437981fa35c41bc83a5047208ec7fc8d88874b03f46b882991a620ee46f781170d220da634e81fb04e60da21bcc1751d9a20ca10ace8d012a3f947d74175877237ba07ecd9f053234c407e8c47025a2f3410481751bde085434c8e4f1bfe0ee46fd83d51d9a37e210acd9f01fa311c0968bcd01a20a6469882090cc60e940ba83b11bdd05d66cf80fd188e04b45e680d1053234c410482150d32198c1ef8dfb02ea0da61d98df282eb))) (q (ReplayFast.packedGroup 6 0x4f40804059837213040e080e5026212f416e810103d6121c037815902e605bc0bd8059084217cc18f853702161a3c1eb849880df07041eb849901161cf406f80e300e2041403741eb808e428c38683d70e7e126426b808b1d5210820dcc1eb01ca04c425e81b907c6156a0dcc1b9090e0e5c1ed8498837312741f1855b0872428c387871b037211640808215098e04f423a854d0b8a086c26741b987c6156c21c90a30e2e1a6c27a84c7037200cc08090a7084107c624f849d07c907ae0f5813103e20ee45a641f183d60ee41d9849f093a2cf41df8a6500aa0e74379869b03e229940a08b2883e3402c56b8921162107ae0728443076600d409880e5164e1b7c32a83e316ae0efc11f8a6e82bb0efc5364001893e127454d843d2132428c00080310e1e293c32b83b5073a2a42098c0e5026207c40f5815d03f6105443c8a89093a138c7db853b1502110c2e2852108ea2a5438c86e90105057676680e503e207ac1ec80350266183c59b8211164e1b9c34d803315b213bc24a801902ba146a108c0e503e2110c0f541fb89820f64766849883e30ee409884c109da039435e849900fe07ec10885c30b8a133c1d88825096e09bc2098217098e132c2a481f10ac1084624f849b093a11d438c871b0dd21d0404183c5099612ac2598419204107ee21a84470d6604020f5c49f093a156c27183bf0766299459e8055073a1bb437b826f1d9a2bf40418b4082633b342a78415026604c424c855b01ca07ac21e8449090e3b9408041eb9f6e132c04186e90dbe1be432c80e52146121c77281ff020103960728ae308fa08945a884e1077e0ecc5398b5903f62c62072c47d082a03945b784ef04de2c1458c853b0a422d8404186fb0d5a1b7411d8af3047223f434082111e0d03960728a73077e11f2072c0e515c60a04550804704920f5c5b081eb1edd0926124847c850311f41f1824987722d42072c22516a203941f18aa081cb039458c423f893e127484140e588fa08945a883d716c2039426d820903f62d641f88edd08fe17c45b64225877211f2072ca7301ca2a841de83e316a1039623e80e507762d42072c03d08fa0394008839307ae2d84045873d0bb6429416b8b3b00ae2db43e9843f0d221c3484841fb8076127c24e820900aa07344d3839c83e3127c24e81fb074507ae0bb813d00ad073e854894a82eb2104302828081ab07ac06a81751b562ee468a805b09b60ec44e480551b4905d662983b1039e05d40f6cbd717aa0f845bc41cf9a72305c1f08d3a82eb073c70a805502ea227c71083871c49073e26d81cf00aa384c1f08c4a83d70ee41d9805b085e07ac6248c17136a17c4221844518a2315430f8c0083d71ffc0f680d103d613841f18a4b1c2907b669a83e31a7507ae7078e0709b6114a0c3c7f1013d05b6311842a817b124c048c4950b45008617282df1381001649a896b036602f40108005012206cc05e901500e203a4327837d0a7a31ec1be867502da053e27d8500812306cc05e901500e203a4327837d1dbe14f463d8fe10042002c280855904922a9c09a8fb70f960d1404882810e0a061a048cb89196a326c11440218aee00fc02280e8800b25ac00280210b4602f40d986b101d23c1c31783031dbe053c2ac8249026a02442ae823f0f8a277a0a7c1b3017a03a431782c303d607b4043814f1271061e45b80bb827a2f02010cefb1271001605e81b30d6203a42bd85ef00423be432583451df62a9c0028e8300ad001605e80e9114e062405d853d0b060cb418181f1030e0894156836302da04d40248705195232bc2b380048af7168c8378056852b088c00d401f852a007c02b8579852203f200fc293003d0bb62a8901080a3014417640e180a20382119c05104650b5e02882d68aef01443d642c580a20b122a8c0510aa10596028816486130144184453180a214c2118c0510461157e02885fa81230144048410380a2040a2aec0510af5154e028860887d701441f5427980a209e22a5c0510bd5151602887ec8a8701443f243a580a20e920abc05102ad149e02885268a6b01442d7418580a206121e4c0510791147e02887f68a3b01442ff451580a21e92073c05101cd143e02887be829f01440a7450180a216f227dc0511ce913de028851e89e701444f2408780a2021a268c0510aed133602890028987014481e410580a2041202cc05100b112e602885d288670144321436580a23a521b1c0510c71067e028819e86c31ac479c422f845e006a1afc051038a1bf2185c29f00ad0b3e6d982af985e0f8c6d7428380a210ca140c0510f9217f4420426d80a21d8c354830884b3143c136422f8a26168a0fec0510f090766221844500ad066e1458ea2829703fc39c409f8296336c1dc8ce1013e33940cd83d319bd066e0a58cdb0336300c04f8ce503b20f8467041d982960ee466d419b83360c120a5c14b171e027c67283bf07ba33820a5ccad03b2322c0cd809f19ca0f5c1f18cdf1806022c023832f1996052c0458edf042624ac43a851310790766656820900a2027c67285f1136a0f8c1eb83dd19c610d46018cdf046633820dfc2131e75066e65686b1171e066c645900b0282332a0cdc09f19ca136c06580670336114c1d98cdc8337014404f8ce519c203ac4b28e7107a60f7466f8cdb16861bc435f4175805e0b3a04fc175037e) (q (ReplayFast.packedGroup 6 0x1de78385cd037206cc03b813103f201c4327817b01d203ac0ce83b90e4505ee0fc8f070372193c0d9837d0a0e17342868071026a1ea414184330bce05ec1a841cb919a0da425c41b980223c1c17b81f900e2193c09a828311fa1f342f381b90ec6208400a8ffc83732294125837305d905be0b780e50af905be5d08acf170d057684d894a82633c1c0fc885a825b0bac4ff40019f9e0002085cacb00350416103829d03950406196822281f30dec1b4880a81ef0bbc2b986b880ff01fc36840f5805e3b22072c29d0615038e27b8fb481bf087418340a38a263dca041c2f904450006000868880ff000432d406f8c0a17f41b1405993860352021c3650a8900ae2d3828d11123212012ccaf19620f5c65a400788f20092001c09900310006001800700020ecc2a64007876e000e001800114ce0efc2094001827a00040018ab907660402000c02b206a0002001c007073200ac0218003097a0f04358854e8007000c02183bf00b229bc20a8007169a08fc32a86df0dda1bdc0158f2100de2d7c0418b031f721ecc0228adf07422b0a037c89b0001016617e80008007010c0018b6900b229b411f86ed0dee042c5ae80831f6e2c0202cc003077e121a021c043000e01642ad83d7093200ac35883f880b30efc021c0070006000402c804300de2d245328455027a2ad2037c4d9086a000c000807f01ca0e5436f8655047e11345364059800e000c000855b090e153426c83d70ae608fc24c86550dbe00b407a8100808700042728007000600ac0218b4914ca15cc11f86ed0dee08cc5a0808315fa0d7c2d2404380060f5c02183d709b214bc0158059046608fc32a86df005a000405186c702822cb202cc23f0caa1b7c001802b000200b40708ac0808700ac536823314d100d60178720800f00ac02480010006001c1dd8765090d001e00084f1000600ac22e8e7308a22b0409e8a6c8007000c0158001008610d421d800700de03dc07080348087000c02c806f0086156c0718ab480870ee402c804300df1c3c32b80030002117406f40598006126c24e9091083a03cc02c807f156a0ee408040598056235c003c02b0002268c55a4003893e126c24e843700b2107420d8003000d016624f849d0e1e196432b86e307360e7425489be806b00ac000814b0a6d00ae0378105026201640158035093e126c24e843701f2107420d8007800e12b40f2839c81f300ac082813100de10dc02c8035093e127438786590cae1b8c1aa839a80df0004037812d094605bc07c8ac1027a05720b7c47f011e154a098c02b025a016400087d907c62d5a07cc0f9025b00ac02c800107b20f8c17e8b5e82171f6400040f980de103c000845b0c3e041407c849f05de25dc239897c820b0ecc03740f980de016424f849b093a287c24680f880ff116c000406f80b200ac00083e3097a13ac30583d9208a1262015c059005601bc03f8105093e126c091849502662d342468a270a6628aa082c123082a006424f809910cd01fe015805900fe03e624f849d082a103c4768099112901fe015849f09361274207848d143d01be1dc802b8056156c021c101008604f42a6404380860002015c00100de01641d980010056117459e402b800200ac037c45d0ab500ae000806f01be1bcc34d802b169a01fc3ec8b4081bf07c411f8aed025a2992015c06f01be01bc000802b00aa08fc379866516220344490806d15ae07e47b2407f80021bb437b849f093601fc1e285170c2d01be22e800080b300040378a7700b21174547405980b22a441d984c080b301bc53b800101f210d421b8a9b0ae603d454a83d700b103e607c86550dbe1bbc32c806f14ee000424d849d010229ec0258ae71536106c20e84ad00060e5207cc06f14ee07c411f8a7d149e08641b040f78ada03e4211406f898204f41df8a4e80b3077c54e400180020ee402c4001800201bc07b8411156903de037805901c704f406fc3bf14c9028e56183d7157501be051800100de104406f80e501c629a409e8aba81cb00c401c8a5281c70394221849d21322c9c371871d08ea1714071813d15822abc825832d030901be051800101be01bc534838b01c7294c07284430072016424e81ff21321b7c3718a6d0caa1c7423f904b08ea3b742e283f114c2299c0f88a59042e0612037c05901ca00c473d813d0dbe426432a823f00de038c55d899d1581038e1c585e881bf039409880df006204f41eb909909a9037e09883d714dd01be5a9838b157100060dc8a8f000229dc09e80a3149d00060dc806f14f606e40008a9b089e00ec0988a9d01ca028c5278e7b0dce1a6c75a90a71515028e1df8058800306e402c80e5082e0002037c1b901ca01bc54d843d214619643718acb1cf6293a037c1b9014601bc54a40a380b211fc07a830f09421342037c1b902620f5c54e405981ca016422381010372130402c80e508723b9424340598372130409884bd01ca01642ad804900de121c85187110e1a1bdc39f904308b2040426b8421067e05ec265808316861262037c0590ab606e4260804909ce0afa02cc0e5026212f40dc84c100b2131c037848707ae126423f904b09923cb42ea810080df00ec24d90a301ee10c40808293054a14dc757842080b306e42608131097a039402c854d006201bc84c848680df153403783d7093211fc051406f82ee) (ReplayFast.packedGroup 6 0x260658513019608640cc818d00121054077400981960864748804100121dd41dc83b1000e066409a809c8013032c10c81f91d22035c0208009031a0294079807d1d4a03a2079c0a520ca01f2074c1f90a22035206bc2130215029668a82450cc2368a04ec3ff013a04f45ea409d907220dc783847304ca3e6a03ec3771f510106748804106c2006a031c05f01a9010620885130a22086410981f91d2206640c680e900820352004c063031a06640048535058e3a440658213032608642a5810704fa3b0c0fc807d076202d428983b312ca027430c816f062a1dec06b8868813b14d413e84bb020e02747558279049a04d43fe409d84ce104406a40098012032c10c809d04263a4427281f90a261f0406a40098196084c748815f026a007c07d8e77031a086404e81f9032613fc288851301aa14e400484c305921474099400980c606640c6819303ce00242cc86070a29027606582131d22027400f80fb01e502760658219033206340c984ff013a003c00e812f21620292095c783154a098c53a409d819608640318e91031a1044003809d03ce04e4061822f092a24e204ec193031a13fc26180cb0426018c748819903863c1c00382371026027413a40f3803e3aac73b40d989fe070c1d28724819701c4748801a8187030c06580d8807300ec2004037807200dc85740e382a21faa06cc0c307660362032c32300c903662268e991dd20c042268e991dd2115c244812300be270c27e40cb87663d1a061c491089a35fc1778f62815b29d408f809e80ef0a8c152805680db0a7c1bc405f885a3d840998495014e3b3407188590a2617344658001077e1b6a020c88b0035001e003805f1999001e0038cd7008230041ec8ecd19a101060038cd700da32240208b8d195605ec00380ad19ad01b6003903b19ad001e06c8817171a030c66983e31802001c65584bf191201dc36f86e70d3a19941d98ccf00aa3b7c0fc821300da327406582030f66329206cc0c3077e334a02fc05f0187051c1f3812b18020364666813119a20ec466783bd171a01542738f67086a012420190490eee015c2318565073a1bbc32c8a6308360e2465c847701e6071c76785250185051e0958c0101b2333409886bf19a104c606c8ccd025630041e9834b19ad04ae06c8ccd02561af41f08cd682570f5466840d981b20f7466b40d987be300481d8c8907260f4466885211d4a412c30b84b105360782020ccab0002010464481f9077a3334056c9b505fa201203bc4d9072a001e003843500ee33341f183d707ba30046688cd304660e4203bc05709e239cc60083e100bd001e2c18007087233541cb8cd107a6017e1dc8cd2800f10d466684b107c60f5c1ee8c0119a208cc6694005823e015a000c007000a01dc038801b05ee240447f8001120609a409482d5026a3bfc194805f121a3fc436486c50d821d5c15c86150b56039c48982292051017e246848b06a10006003800500ee01c400d88ff0c9e000409a836f003206840878eff06520d14489863d00be243476284890b96242408f80978b16015a02fc9130292175c11485f8800b001c7568097000a000402f826119ee124443985871f2d025e002805f012e33dc42985891f2d025e7568006800b000402f8255000e0d9c04b80ad000a214a056c00100be09840038eff065219447b08491092612244398ee9003221b4207875f10cd025e0038eff1e0e10d40568175012e015a056c07100be001c77f8f070ca204d408983031f2e057405f85591d823dd429e83ea812f1df4003405f800e3bfc488805f1226025c48485850b4635548538056812f001c756805f122600044888641000e3bfc1948857034e124c00c84890452000c0a2890c80bf244423990ac8003243c003813500ee00044cb805f068a0d0c4a589990032025c1ba8685132211c476288ef1319025e783800680bf3bfc0034001800e000400c807721710006000886f000e01ac774886f11fa001c09a80ad049a093c78c8f071dfe19fc02f897b0162025a056c007015a025e4b181471dfe0ca4201886f0346026406c866b0cfa4092000c0711ef2025c20a80071dfe0ca40d08963028e0d640d98159026a1eec0568001025204ac4ac898d0b82039c1a840079ed201c43468007026a054c141852b0262179c54241319ed201c400d81530b9a04d414187df03761a3412080070f8e3e541dc815702d6179c7b487df03761a3412080711f2a04c40328f190b0105ae7b4868d026201c409a82830b9a1f7c0dd82411f2a1f1c1dc815709fe3b5c09285e31e321f5439188fe82af04d418c80e7069d054e7b4807100361f7c27f8ed7058904c67db868c80df01dc77f806f0262141c77483570a0a0ee4752906503960dea0a7c3b91dd101be0fc864f1dfe04c41b9814f00de01dc7748ea502ae07e40e7826d02a5055e24a895d0c02122c0ab850082a7170c61b8d9d0ba20ee46e98dbb0ace1202037c1f900e2006c0fc8f451dfe01dc327837300de0d0c0a78153032a06e40b5415383f23bfc1b98308829f054c189814e80df3bfc1b981f91e8a01dc327824700de05ae2e8870480df07e477f83730c9e01dc037816b061101be1238f4503860d442f0806f0e0a107c3b1406f8b9601bc2c985970d0d06e620f88870a0240440f7419d854a0a3a0bdc209041a3222098c1f91039)))) (q (q (ReplayFast.packedGroup 6 0x122405f83ca810b1e743cd407380e6263404380850a2602a40ac850510de000c053804500e22dd2042c64d010a02c2054c07f00e6207a03fc493003101ce03f80730ca2124c4c28495133202a44a5858b091a048c2da83c9132225ec1e18ee907660efc28980f7121e02145fa40a9a17201fa039c07f092625c403f84951332261480c807f092a266431f81a9008a01cc3698743091a26447a887b0810b01ac60c407f808a00640d0807f133202a44b883710e561b643418085130a11cc4cb864d1ec221bc00c80031725021604280450e561b64367822b069a0f6c74940a980fe266400c894b1e0e02a417b89970b0e1a144c884890b460012054cf07015202b44cb40a9929601fc4cc80a9003102b617d80ac8163144c487407f80fe252a056c06f121d01fe248811f0c9200640878f61008a21bc053800317f9011609a8001008a252c03f82f512e202e44c685c1019a0584056864906c6178c1a480b0815b252c000804500fe0bd44b880cd02c2006405c898d01d2265c4cc83530d0a02b47ec8990819b02e44c68001008a01fc17a8971129603a44cb84951332401419c85870da61d0c23989851fb21ec44c840b981d2021e238899680ff3c1c0438681129603a44cb897105ce01142388473131a26147ec807f1d32269402f84150796112c170408781d2265c022800105a2428203fcf0700020b4409b8681036a02e420a808701d9011603f8495008a3bfc4b8894b02c202c624880ac808b01fc24a801912b200040228971062e0d144cb894b12c603347c8886e808b0ca403f84950032192402282d5026a0d9c0d2894b0692178c1b18491091626144c8811502c619ec33e871f0da60db464b8613132e036c493407f93322564000807f016225c418b8eff132e0d0c4a5818312c502c64cc807f091a26442eb8493130a252c2c58f9280ff266400c80b100fe21bc0228505060102c60008317132e252c054c4730d0a2614042c489132101fe00c8959008a04a44cc82d512e218fc19286d50cf2252c0b480d1028501164ac81291e0e25c416f804500320d6c000808510de02a403f898d08e2109a03fc1a5092212240918999132225ec1928149016201fa054cf0712e2256416f804500322614088800700523d7c08e80fb130a11cc40f8519132d0216022800101e606d4358841501d603bc73880850152152a022c9590002252c2138f0712e212544cc90050daa1d3c16f85ad0b8d007e00f8045053e04ba0c9c9850a6626220bdc793105238e41e88e2e82e70bc425a416b842e1444169416582ee26aa013c02703d20d720b0c3370031057e0ce8e7c8097148c025415d880e0582098c4c9026103d63068a36807700ec07a415789d206fa0a9c4f1070d052e21a8234828f07040b240af815e0d8a09cc06d108904c625d8276825f0a241508c86808b015c07e8287003d008e011806d008a309a08cc00310e1045e4da8445000d043617288e680b3057c03687d11a41012e2968c72808b0a2460a40298002144c0008029021a0bfc3408119009600fc0268045001a01640f3822310f2124419d892b06a6160202cc02906020162086c10d00523e6c0748473123904360868001007e0cb408f84950ba2168a086c001007e012c1118029008a3de434081e700b3000401f804b005207e4022851300be144402c40299e0e000417a82fb05fe07e409a804b007e01340228029001a04343288eff07d20ca475290a7066605e42488435091200641fa812713f226d40e9838305260d1c31d894910be073c0d089ae821b000417d82ff0a823bfc774882f009a01140068ea5214e0ccc248848904b6161c24181268217238c67884471cb9041e0008bb8800b24e400240f385760002074c5130001036610b800081af21942058970813b1374837402f805e32cc04e83bd10690276017884b1b72036406b8da9056e02740748d1c81af0364017884b1966035c3aa40e9822e198206ccacb177e05048058da8813b2efc017813d196500be04e8bbf005e06ac0a08da8813b2b2c017c0e91b9600bc21b904f1b7100be0748dcb1a3a00bc6d480d9013a373c2b284df0b8a041c2c78bbf0e8a0ef437280811b71027668e802f1b5203640748dcb01e6366c8278db9013a36fc3b883b7177d03ce22e86d70296202a06cc29f050a0a5c6e78d9b1b62139422d8464805f413c017823d01d20f04079821701b23b8422d83fa81e736e468e80810dce1a6c27080f3177d036610b8503037a3b843da83f701b20fea017c0e91a3a00bc0fc82170cc236e4026845907623f341d4402f805e36c40bc83ed0ea900be68e810b1b9e137c0748dcb0aca08f45df802f0b1e1d446e684e30b8611ea017cd1d09be00bc0e887468217116c2e88724820f137c14f85c515ca0552079c0351acd03a607480f3020e21e46e78d1d1b520a7c2b58846820f1ac477280ea81e703a4227904f1a3a36e401d86531b9a373c04086e70d363ad48538db081d303cc22e80e91b7103ce2b9844f03bd03a630f81f481af347408687151a3a043441d82911b36183403440cb84fe0c32052c20704162eea04eca631e520202031c939023e001a00bc33b0fdd004e009875d0d5d003e09e80068013005c3b185110a2607e41c782b300c6005c1c784ff03ee0024858800f157e05cc0fe407d88e2277a020cf0710f5) (q (ReplayFast.packedGroup 6 0x1b6423786831726058c08c8003017e03ac08e81310b6a17b4198864d035503de053805f034240c41bf8c6081df006408881b5172603bc7a18003025103be4af81111e8102a6052805f04b902960158060813b027418e40a3823e070204ec32b066e236a049c02b052900fe015809c807700fc5fc4039835a0002013c165004d004e2498ee90912103c00981150146043434280f68027004c05280a901261a1407740138652004c0754037807200ec01b41c1954a0c7404f408586820e0202ec08514fd009e042805c802300440134119810a046206bc08501ad06fe0428732837b021448f41bb810a0c120dcc085059504ee042813a836b021442741b3810a0b320d6c085102506ae042887c834b021429f41a38022134a0d0c0850c8d013e042804e833f021484a419d810a1de20cac0850d0105ee00884a482eb00441c6416b810a24720b4c0851f350596042887e828f02148324143810a419a053c085014d04de042888282630214439412f810a2192096c08510e104ae042886082530214431411d810a219a08ac085113104360428896820f02144514105810a2282080c085113903de042888081df021444240eb810a21b205fc08510d502a60428854814b021445740a3810a2142049c085115900460088085882a3ba42828085005602a2043c7bd05ca03da042c6b1082a03ac3d1808501460ec42898086810b10547aa8629213e189c0da8093010a1ac44b287f308d6029482183ae814b10540da80930d62124c2878049075d028e04281b50d62105473883350a8502163588294809f028c353404180820214052404181de013c1dc8bdb00822e8c20a802b17ce17540b2809e814b013c1dc8bdb00822e8c5e780a5124602fc04f8be70be21b0c5f140ef96f6013c1dc8bdb00be0f8c5f240858a26021205fc7d717b5010616e858d024a08745e7809f00822f9c2e287b8808304942c6804f07662f7417e8be5043a027c5dd8213176207e420a83b917b6206c22284d9072a1b7c32a869d008102160008bba809f02fc5d182dd00be013c5ed8be507ba2f82027c0bf1746013c1978084817f02fc5ed8be101de0f745f240ef817e2f6c5f083d11d9a2f7a05fc0bf00be2f9205fcbe1017e017c5f28be107a62f7c82783972092027c5f1821517cd02fe1f08b7a811738941498dda804300844f482db139d021e78387f50d6206d420a8ed11e0e01cc049805f05c2022c07780bf1012021c44687691dba0c6c2648405091611fc1d382a681f707644da40c59f8a051a04ac0c518fa02540158c4e818b03146278095828202545c040c581f607e40388b81027a302c06281ab184103ee07d8c2102021dac5c0410181f6308409e81ab181503ee07d8443136903ee63380f3181604f41de8b8080833af413984610472010207cc02b1eca05fa071c43b0872015a057c441013d024e3588f78803b038c19d4015919a024c1e5830f011e067c00a801d015d012e338804a81e7413c02540c5841200ba046c0f31f51012e025802f000208645f582170282382a025c02f000204d407c80fb02023f94125824f031e0664062808d020a017c1108beb0096429409e8cec820b08e407d80111a9635e40fc802f1c16088c1db8e4504e61a8434e86b70d220414676802901be16546f482711ca50406017800101f203ec774868081f71ac4080802b044503e610f84e901f603e41378e5481f72fac2748d79005e04d46c7824b0476075c0178c670f8e16e207cc2130a5e1e8c3c88c7281ab0e7c06a40f7825a1ef2079c0f30d7503b6003843b088e388a04bc113012d037e07f81ad0aa20daa06dc1d91cae111c67640cf82ee3aca066c0f520be28da05cc54705d60432051c46f08e622a2045c2e10116314a050c5090b9e00ac0e2852704b101a61d5852880cb033c15a402b8056033477f402b819a02842e884e500ca3b54015806901461324183830102d606347e340a380ca0f1a034c5d100ca168a015c0650ba2168c2e8806500d20b8c2728795081e105476a80df019a02e416a83070602028c08f813101b600ac095809f0cee098c42640db87de3c32034c5d11ba9019603284e50ba21e5406680a100d23e4412b406980ca08f420a896480cb13942e8879505aa01943408045123a04d47f28471049e063c061897880cb033405c805f014e115c167880b06f612442078093119a01a403240cd8c1a13942e885a10ae202e41a983750ade0d8c09a82f3019a029c02f8ee902ea0ee410b80f8819b10540ba850b0d62174427280b91ce203ac4b288190c1a03d42d0835106a615bc193837306ea3b6c11840b98ba202f201bc037191902c63068f02813b0bf40588ba1020e07e45eb809d07722f443ff83d716f22f4c83b811681630bf45eb8bb9008a155c5ea83b90ffe15a45bc409d97aa2f5c0f683dd20922f42044c2991d9e05ea03cc15b0bc60cea02ec11f0f06001a002c09d000900f635883bd077e025401e80710442144c7748fa10116022416587f50fb500f601e805d043201e204ac071077e3ba41db805f0d620ef410c8513016231cc4058095059502c6774880b05961e7c025812310f5012e02583cc815b00a47e6403f807e2b2c6ad403f807e08f4712403f815a00fc6e98207077a39744da843514ae39ba056c0e5077a397408586671ba502a635882c4810f) (ReplayFast.packedGroup 6 0xf424884951e06051c09d87ae804f12542488938804b12542488f03004e0034207848b00c6253401280070172021c19b815d1421018e7818063174e001a031c49509223c0c55282f1009f00c409e803e809b01cc4aa8977130e25840598982804b1cd44a6400d8c9212547748491094e047c0c5818d001a13d401280a51f8a268c27881530c1a16940d185751e3e013c171804d14ea102c06383ef00c5013645c809e804b12440268073004a003427a8649094e063c0c68495023e122c774805f00f205c418888930146191403d846900ce081403282630132311419b89c680f701cc448839700ea0ff44a6813702e6276203cc491004a3ba4026800d09ea1924253818d092a047c245832900ca01e4448807b0246069203dc0a70e9a0254421813680f30ec4233406584be01cc0da806705c60814205826300c901360128491001a1924253818d092a047c245804d0c6601ec23480e3009e01e41168cfc80f73a7c0b6404d89220034324848b009a139c298404d804a124424a811f1dd2013474c89c3060203b2026c491001a13d424a811f0d160094774804d01da0c041f7804f00ee061c07382c1159a01e62058320809b03941f74025801a03a4024400d892212542458ee900be0034053811f00f2009412f8c53060e085c02640258a2600040124079895e042c06d8443088e0f84602400d80be003405b8c7280cf0414238810080c704ec04a404d98e6009413581b88063019c07540258092202a00ac015092a01e200ac64d091a24a40d8840f002a017c249803100c612540128049005a04fc0268445022627746db83c313cd0096326848d125206c4207801500be018c024837b02ee0092018c063092a3c1c02f802d01c2124c031805f005a3bfc24a85a30326073c2148589214e00c2031c49500c63c1c00082fb00f3266c24984731311018e24a81be80ab14cc016400d80aa183430580a50922122c24a826b005602c47e28a87079e3c6c00685e502b6022202ac06300aa00f404940638c1a182c03184970b3a029c1df80a502ae00ac06a905f0fe9018e1f980a50c06151202ac6030c1a124425189b90189012602a803d209e0ee401783e100922dd409e8bfc809301242738713014d01360398a1d00f612d4083401d855200c200bc01700320cf400e82ab0073000c08f401d9dfe06fc03c87f8802303040084017802e00e419c84951dfe06c42468195003a1fac0be80c10052124c81b83f51f9a15dc2fa80c912dd005e24a80171dfe06fa00bc02d0556000c0268d21002e00d2026c2a502be304c7e6804d07c6346201cc2ab005a03dc2f980350006005e07f8c39005a048402684848007124402f8073002e000401c8eff1e0e0bec19481470076124c0018ee909120064299840f00c5000e2498ee909120064207800300c704c44ca897f021e0572001c4930026161c0018c82807701cc214899b025a18f40d384930912006408c8145132500e600b80730922017c0df8533017600e40b5849301de029c1a9801918c2018c0d04039832a00040fc81350b86161c780830100760ab401c885d03ce04f4238818f0332360c02b86a30052037c1d68e6281770004289816b0fea422200bc0730922017c01680bb206e03f400b842905ce36b42c380f8802f03f4248805f005a02ec81b901b092616dc2aa801681fb124405d82d500be00b481b80730a6603e6098840b096a00bc207897e8177124477f81b71e0e19440a380f90262053c02f837b09261224001880b011e0c3c08180ba81f3017c016853300e5038617b82fb00de08a205dd00b015502061f18bfc80ab017c0164031806236f404082ab00be00b41f18054810304945658031043a084c3e1869509d2177c765802c80631ad4155805f00620ee401783e100ab051c61c40358392057c1c28033851603f2016c02d007a2f02016c02d209e00c665a803d017500b66dd80f91a3e13840198cb5005a1b9c34d8d1f09c200c40e685d50416374c0158daa806700cc6e9803520ee038416c40358066374c6dd80f91a3e138461b837b02120204373869b11b236cc0cd80350ece36746b486731b5500ce6dd80f91a3e39ec22186df0dce1954386869b02aa36ac2088c3710160dec0198db302f204346e885650766370422f805508c6085c1ce841b030a22aa086c44f027503e616e80f88213110c21b8dd30c3e374207cc13d1969031626680c5015216ca077c32901dd03de68f8d170be63482077c0a9067503ae01e803e808f0aa4003403f808e2f5401f83b917a1011e01f8bd100be2f5c20183d303da06ec5e9403f807e017c5eb403f808e00fc83b83d717a5011e1c980ea807f0e4c0758393007e011c1eb819f17a500fe0038ba117a200fc2ea8bd881d714bc3c440d79dee03e43a984430b7502de24a80a680c70b941b38159016e035c03140b785ca1244087815902c21224075814902c602dc33e81310da6042403940eb932a075407540d782b2058407780d702d103be0ac8161032206cc06bc0730032044421a81b505aa035c07b8d2f08e61b642378683172603bc001810d024602fa06bc0a7036a045406b81a1012a11bc4b6811d08e625ca08ec649086a02942da811f02ea0ee40ec81ab1861045600c811105aa34bc36c86831726058c001848b01d5043600c8111086a06d416a80f71a5e))) (q (q (ReplayFast.packedGroup 6 0x13c003400b804202f2004c05f001601e4012800f0016002401e81c9008e05fc0468058801f002c03c80250022002401e81c90412003c01584110fce060402483e30c41004600481c9002200b4012800f00561044055804907c61f82008c00b00f1003e0158009007a072438282090299002e0fc8009039200940058049001e39dc17e8011002e26d421a80a700c2024200bc0170516203a00bc0091bbe0a5c6eb400f801e07e4012800b0092005c17e87b70023002401e8011050a233c0a0801189ca00f40e4806101a9003e0058025001e004200bc02500120724036801f00ca26d402f8435016a245c00b400b804a07e400481c90036012401580350016078c03a8029136a0ac408d401b828e017c02481c900560ba401281f9001200f40ed81cd0d321b9400d8217003a10343f380d1004639ec6508d828047002427c401d804a01240158009007a072400e862107c6060200ec1f9004a017c024801d0056006c014817900460f8c4da84351ebe11b2011c1c905d2002401181d301a20f84149845300960ecc72440238012167a00ec147004a017c00481c90056022c12980570526026c5ff401b80120724044802c802f00240e4802300c60f8c03240118022002401e803f053a2e2a008c2850522001a005c009054a00ca004c049001200ac02f8025003a07240058011002e0004208807c802f00f40e4807705560824020401180f2002e00e81c90012017c01281f9042e002c208801701fe021c21a856302361234448400b83920ba4012803d006e01dc03f81cd0082027c3cb8698801300f400d81c9003a0094005803d0446079c0088e8511ca01440044011807608043d080ff005204d4008400b803a00f40e48039004a010c000805b001600ac15580d700f1016e0218001004a00e400e802b0fba00f40e4805b054a36f42dd89b480b700f40e480688087009401c805f003a072402d8435001600ac02180ff015a235c03ec02d002e0aba021c1c9007a00ac21a802500fa0aac0418080801710d4012857f057a090c047804301fe3f340058084811f3b54054825081030bd40de405b83f2009401c805f003a072402d80ff0056085c0408087936a017c0e4802b05d200f402085291aea1d6406788228103033c00b405b83f2009401c801d005626d403f4039803a07240128081004a00e400e81c903f2125478a805b032a08042ba8f630d3e1c040bd815101423ec201cc01d0392009401c80818002023c1004039804a00740e48039098a020401d820100521baa040c4e5019900e600e81f9004a00e4365805b80a2045c04040398392007401281950401007600e8179003a016c742803880b700740bc805b003a00ac01cc0390049016e40e801d02f2007402d82f50e4e0d4a02dc513003a009402f8eaf10ee00a4016805b053e144407a85de803b00740158086811f00f40e4807902fe023627280611e75020601e8080810f021c00ec14700390206776803f027e2e42023c03d011d007602380fb03f20004012805f005a00740404047808e00940e4805f05d20234406809501b2024a04ac75901a203c2049cd7b0552327a046c03d17220aa45f84047808e017c01e81c901f602340b782090c31023e1048207007d011e0238024811b00f40ee81e10d32023421a86e50416023c0f984b0811f16fc0ff8126811b10d438181f3172d011e0e480e5008e27d2045c2a90af102263f083e30155021e306857500c23d8a03fc1c9032d014614b805080f3017c000800d00f101f6416802480df01bc17b881c8093012403e83b91dd20004289816b076201cc0a19001026a0ef41c9812f12d2102407980cb042e1f340ce818f094e189c235847112d901f61dc8ee90002144c0b580730762050c800826308e202fc132847300f9003e0a0800e80fb05a40d2802e80f7012402d4079845200b2033c00d0266000481b802c80cb109409c848e80c701b40454051853a027a00fc01f0049010e78b8077015d00ee14d8024804f05640138021001a00162d18004804f009c01d802505aa01cc04c833d0c36043c0b3403b804a009c19e8021001a00ea013c4890042003401280271492043c0ae840f1461009e244800d132a0094087815d036e00342078471144a030c001402580e6009c207894500c6014402180251286122477f832912ad018e03f80438086251a028c00d129d010e012894300420fba013c027004b017c1b3800d011a0092013cee9128500960e7802c804306dc3288ed905f6000402f800d01c200b2006c727004e018c00680a50c1a009404f400d8086009c010800d0772017c24886490b22014405b85be80870084013800d0772017c24584a30922192424a862d0c66010c2c8851f09e6023c0c485be80c70084013800d0772017c24584a309221924015859100c618cc0b8851f028e023c2df4063891600341dc80210056009c02f864900c60ee430885dd0766052a010c027001a0ee402f84910c921254010806500ce018c77f40678056089c02b862d0c6605c42af8147201604ec4a3893f17f50196006805f004e124401080670772125418080790652018c2e0806480f30084006805f004e12440338307042e0c0401584951126027c06e89f7013a01f2033c3b901521734031c14701ce0fcc2df4021804e1244003806304be008405287aa80c7) (ReplayFast.packedGroup 3 0xc0378078800f0c5c001c007024a001c000802504f60074015801b0092008c039806703522b7436a86a500f200a4221800300b9001e0128009008a017c003900b005600340df851302d6161c299800e800f017c28885130fea001c01882dd08220352004c1f9005a0124805802b042e0884011801b17ee005c00f8053088639ec37086df00421a742088009005e144c18082ad076606bc008402d80be144428987f5003a075c03d4027804e3ba2010c021027a007a004c00901a500a6004820e8047002468c40218012321200fc009173900760048d1480370024690401780123412008c0091a35003e0048d5a800f)) (q (ReplayFast.packedGroup 2 0x141b78128801f003402f807300160154098400b8022002c038800f00f1002e0088003002e0024003802505ea0054774840f00360064005848d09260dbc0bc80970099006e0088027000500560088003002a009c00c40178ca2000a008cf070005002677f8002800f001c004400f80d60004805801e8013) (ReplayFast.packedGroup 0 0x44004800d000e000c00b8025001604c4096800f00020bd409580130306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23777 : (runProg 6 (evenMask 217) (s23777,get4 s23777 0) p23777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h44 h76 h86 h88 h90 h100 h102 h108 h110 h112 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4460 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z975,Z5731,Z975,Z975⟩,⟨(R Z2029 u111 111),Z6889,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u110 Z3213 110),Z7633,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4818 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,Z6043,Z1287,Z1287⟩,⟨(R u110 Z2327 110),Z7026,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3455⟩,⟨⟨(R u65 Z441 65),(R (R Z5195 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6327,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2633 113),Z7162,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨(R u15 Z730 15),(R (R Z5397 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨Z2961,Z7382,Z2961,Z2961⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4638 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1016 116),(R Z5825 u120 120),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2108,Z6910,Z2108,Z2108⟩,⟨(R u63 Z3244 63),Z7676,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4887,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1304,Z6099,Z1304,Z1304⟩,⟨(R u112 (R u110 Z2494 110) 112),Z7060,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3503⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5290,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1495,Z6423,Z1495,Z1495⟩,⟨(R u113 Z2732 113),(R Z7214 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5420 u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1789 u36 36),Z6752,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z3013 u90 90),(R Z7501 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5856,Z1167,Z1167⟩,⟨Z2146,Z6962,Z2146,Z2146⟩,⟨(R u63 Z3269 63),Z7732,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5082 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,Z6147,Z1371,Z1371⟩,⟨(R u113 Z2530 113),Z7099,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1525 u22 22),Z6539,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7240,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6804 u88 88),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u127 Z3063 127),(R Z7537 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4786 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5983,Z1201,Z1201⟩,⟨Z2189,Z6990,Z2189,Z2189⟩,⟨Z3353,Z7774,Z3353,Z3353⟩⟩,⟨⟨Z383,Z5141,Z383,Z383⟩,⟨(R u12 Z1402 12),Z6230,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2551 49),Z7121,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3633⟩,⟨⟨(R Z693 u46 46),(R (R Z5356 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6627,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2884 u52 52),(R Z7309 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3880⟩,⟨⟨Z939,(R (R Z5569 u90 90) u120 120),Z939,Z939⟩,⟨(R u38 Z1940 38),Z6832,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z3153 127),Z7581,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5737,Z982,Z982⟩,⟨Z2040,Z6893,Z2040,Z2040⟩,⟨(R u110 Z3219 110),Z7644,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z226 65),Z4838,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,Z6055,Z1292,Z1292⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7041,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3462⟩,⟨⟨(R u65 Z450 65),(R (R Z5201 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z6354 u88 88),Z1447,Z1447⟩,⟨(R u116 Z2682 116),Z7177,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3688⟩,⟨⟨(R u15 Z741 15),(R (R Z5402 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6734 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2981,Z7422,Z2981,Z2981⟩,Z4044⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨(R Z1046 u22 22),Z5830,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6921,Z2121,Z2121⟩,⟨(R u127 Z3250 127),Z7689,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4892,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1308,(R Z6114 u88 88),Z1308,Z1308⟩,⟨(R u49 Z2509 49),(R Z7082 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3519⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5298,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1500,Z6455,Z1500,Z1500⟩,⟨(R u113 Z2743 113),Z7218,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5457,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u100 Z1799 100),Z6762,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z3017 u90 90),(R Z7505 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4752 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),Z5868,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6972,Z2156,Z2156⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7740,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5087 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,Z6170,Z1387,Z1387⟩,⟨(R u113 Z2534 113),Z7106,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3593⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6547,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u63 Z2826 63),Z7249,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨Z864,(R (R Z5529 u90 90) u120 120),Z864,Z864⟩,⟨(R Z1918 u102 102),Z6811,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z3099 116),(R Z7545 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩,(R (R Z4288 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4792 u22 22) u86 86),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1236,Z5999,Z1236,Z1236⟩,⟨(R (R Z2238 u108 108) u111 111),Z6995,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3392,Z7817,Z3392,Z3392⟩⟩,⟨⟨(R Z400 u88 88),Z5147,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u12 Z1408 12),Z6246,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7128,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3642⟩,⟨⟨(R Z697 u46 46),(R (R Z5365 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1617,Z6667,Z1617,Z1617⟩,⟨(R u49 Z2927 49),(R Z7318 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3884⟩,⟨⟨Z949,Z5601,Z949,Z949⟩,⟨Z1978,Z6840,Z1978,Z1978⟩,⟨(R u127 Z3164 127),Z7590,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4490,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5745,Z998,Z998⟩,⟨(R u100 Z2063 100),Z6900,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3225,Z7651,Z3225,Z3225⟩⟩,⟨⟨(R u65 Z237 65),Z4857,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,Z6067,Z1296,Z1296⟩,⟨(R u112 (R u110 Z2386 110) 112),Z7045,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3488⟩,⟨⟨(R u12 Z472 12),(R (R Z5206 u22 22) u86 86),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1478,(R Z6363 u88 88),Z1478,Z1478⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7195,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3701⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2990,Z7462,Z2990,Z2990⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),Z5837,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2134,(R Z6949 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3256 127),Z7696,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5057 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1345,Z6126,Z1345,Z1345⟩,⟨(R u49 Z2515 49),(R Z7087 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3547⟩,⟨⟨(R u79 Z551 79),(R (R Z5316 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1506,Z6487,Z1506,Z1506⟩,⟨(R u38 Z2765 38),Z7226,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3823⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5483,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6768,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z3045 127),(R Z7515 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4252⟩⟩,⟨⟨⟨Z88,Z4760,Z88,Z88⟩,⟨Z1187,Z5958,Z1187,Z1187⟩,⟨Z2170,Z6976,Z2170,Z2170⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7747,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z365,(R Z5108 u90 90),Z365,Z365⟩,⟨Z1392,Z6186,Z1392,Z1392⟩,⟨(R u113 Z2538 113),Z7110,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614⟩,⟨⟨(R u79 Z647 79),(R (R Z5341 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6567,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 Z2850 127),Z7266,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨(R Z889 u22 22),(R Z5536 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1925 38),Z6819,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z3112 116),(R Z7555 u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4797 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1259,Z6026,Z1259,Z1259⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7007,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3417⟩,⟨⟨(R Z405 u88 88),(R Z5169 u120 120),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1413 12),Z6290,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2575 113),Z7135,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3649⟩,⟨⟨(R u110 Z707 110),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1631,Z6713,Z1631,Z1631⟩,⟨(R u113 Z2943 113),Z7331,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨Z965,Z5656,Z965,Z965⟩,⟨Z2004,Z6847,Z2004,Z2004⟩,⟨Z3186,Z7597,Z3186,Z3186⟩,(R Z4400 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1006 116),(R Z5820 u120 120),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2084,Z6906,Z2084,Z2084⟩,⟨(R u63 Z3235 63),Z7665,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4881,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1300,Z6078,Z1300,Z1300⟩,⟨(R u110 (R Z2399 u102 102) 110),Z7052,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,Z3495⟩,⟨⟨Z503,(R Z5224 u90 90),Z503,Z503⟩,⟨Z1482,(R Z6399 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2707 49),(R Z7205 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3725⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,⟨Z3003,(R Z7492 u88 88),Z3003,Z3003⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4684 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5842,Z1129,Z1129⟩,⟨(R u44 Z2139 44),(R Z6958 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7710,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5076 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z6135,Z1364,Z1364⟩,⟨(R u113 Z2526 113),Z7095,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3564⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5324 u22 22) u86 86) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1513,Z6507,Z1513,Z1513⟩,⟨(R (R Z2801 u86 86) u120 120),Z7231,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5496 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6794 u88 88),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u127 Z3056 127),(R Z7524 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4776,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5967,Z1191,Z1191⟩,⟨(R u110 Z2180 110),Z6983,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3324,Z7757,Z3324,Z3324⟩⟩,⟨⟨Z375,Z5127,Z375,Z375⟩,⟨Z1396,Z6203,Z1396,Z1396⟩,⟨(R u49 Z2547 49),Z7117,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3618⟩,⟨⟨Z671,(R (R (R Z5349 u22 22) u86 86) u120 120),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6599,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2880 u52 52),Z7282,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3874⟩,⟨⟨Z917,(R Z5559 u90 90),Z917,Z917⟩,⟨(R u38 Z1931 38),Z6828,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3128 63),Z7570,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4806,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1282 u90 90),Z6034,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2317 u46 46),Z7015,(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),Z5176,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1429,Z6302,Z1429,Z1429⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7150,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3666⟩,⟨⟨(R u110 Z716 110),(R (R Z5391 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1654 u88 88),Z6719,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2953 113),Z7355,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4006⟩,⟨⟨Z970,Z5725,Z970,Z970⟩,⟨(R Z2024 u111 111),Z6883,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3201 u46 46),Z7611,(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5732,Z976,Z976⟩,⟨Z2030,Z6890,Z2030,Z2030⟩,⟨(R u110 Z3215 110),Z7641,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4819 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1289,(R Z6046 u88 88),Z1289,Z1289⟩,⟨(R u110 Z2329 110),Z7036,(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),(R (R Z5196 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6343,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2635 113),Z7172,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3683⟩,⟨⟨(R u15 Z731 15),(R (R Z5398 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6729,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,Z7397,Z2965,Z2965⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4640 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1017 u88 88),Z5826,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2109,Z6911,Z2109,Z2109⟩,⟨(R u63 Z3247 63),Z7677,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4888,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1305,Z6102,Z1305,Z1305⟩,⟨(R u112 (R u110 Z2495 110) 112),Z7067,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3505⟩,⟨⟨(R Z510 u90 90),Z5291,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1496,Z6446,Z1496,Z1496⟩,⟨(R u113 Z2733 113),Z7215,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3738⟩,⟨⟨(R u15 Z760 15),(R Z5424 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z6753,Z1791,Z1791⟩,⟨(R Z3014 u90 90),(R Z7502 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4722 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z5860 u120 120),Z1168,Z1168⟩,⟨(R u44 Z2150 44),Z6965,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3271 63),Z7733,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5083 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z6163,Z1375,Z1375⟩,⟨(R u113 Z2531 113),Z7100,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u12 Z586 12),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1529,Z6542,Z1529,Z1529⟩,⟨Z2806,Z7241,Z2806,Z2806⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5519 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),(R Z6805 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3071,(R Z7539 u88 88),Z3071,Z3071⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4787 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1202,Z5990,Z1202,Z1202⟩,⟨(R u44 Z2191 44),Z6992,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3357,Z7796,Z3357,Z3357⟩⟩,⟨⟨Z390,Z5142,Z390,Z390⟩,⟨(R u12 Z1404 12),Z6231,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7122,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3637⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5360 u22 22) u86 86) u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6631,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2885 u52 52),(R Z7310 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3881⟩,⟨⟨Z940,(R Z5571 u90 90),Z940,Z940⟩,⟨(R u38 Z1943 38),Z6833,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3154 127),Z7587,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z5738,Z984,Z984⟩,⟨(R u38 Z2046 38),Z6894,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u110 Z3220 110),Z7645,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z227 65),Z4852,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z6059,Z1293,Z1293⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7042,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3463⟩,⟨⟨(R u65 Z452 65),(R (R Z5202 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z6355 u88 88),Z1452,Z1452⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7178,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3690⟩,⟨⟨(R u79 Z742 79),(R (R Z5403 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6735,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2984,Z7423,Z2984,Z2984⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),Z5831,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2130,(R Z6946 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3252 127),Z7690,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4893,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1311,Z6118,Z1311,Z1311⟩,⟨(R u49 Z2510 49),(R Z7083 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3524⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1501,Z6458,Z1501,Z1501⟩,⟨(R u113 Z2744 113),Z7220,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3763⟩,⟨⟨(R u15 Z766 15),Z5458,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z6763,Z1808,Z1808⟩,⟨Z3018,(R Z7510 u88 88),Z3018,Z3018⟩,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4754 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1177 u88 88),Z5887,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2167 110),Z6973,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3294 127),Z7741,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z353,(R Z5088 u90 90),Z353,Z353⟩,⟨Z1388,Z6174,Z1388,Z1388⟩,⟨(R u113 Z2535 113),Z7107,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5337 u22 22) u86 86) u90 90) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6562,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 Z2846 127),Z7250,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R Z885 u22 22),(R Z5531 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1919 u102 102),Z6816,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3101,(R Z7546 u88 88),Z3101,Z3101⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4793 u22 22) u86 86),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1247,Z6003,Z1247,Z1247⟩,⟨(R (R Z2240 u108 108) u111 111),Z6999,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3393,Z7822,Z3393,Z3393⟩⟩,⟨⟨(R Z402 u88 88),Z5165,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u12 Z1410 12),Z6254,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u113 Z2572 113),Z7129,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3644⟩,⟨⟨Z703,(R (R Z5366 u22 22) u86 86),Z703,Z703⟩,⟨Z1627,Z6670,Z1627,Z1627⟩,⟨(R u49 Z2930 49),(R Z7319 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3885⟩,⟨⟨Z960,Z5603,Z960,Z960⟩,⟨Z1998,Z6841,Z1998,Z1998⟩,⟨(R u127 Z3165 127),Z7591,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1000 116),(R Z5750 u120 120),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u112 Z2065 112),(R Z6903 u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u63 Z3232 63),Z7653,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4876,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,Z6069,Z1297,Z1297⟩,⟨(R u112 (R u110 Z2387 110) 112),Z7046,(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3489⟩,⟨⟨(R u12 Z475 12),(R (R Z5207 u22 22) u86 86),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1479,(R Z6370 u88 88),Z1479,Z1479⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z7202 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R (R Z5410 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6740,Z1712,Z1712⟩,⟨Z2992,(R Z7489 u88 88),Z2992,Z2992⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),Z5838,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,(R Z6951 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3257 127),Z7697,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5073 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1355,Z6130,Z1355,Z1355⟩,⟨(R u49 Z2518 49),(R Z7088 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨(R u79 Z555 79),(R (R Z5319 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,Z6494,Z1507,Z1507⟩,⟨(R u38 Z2767 38),Z7227,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3826⟩,⟨⟨(R u79 Z792 79),Z5486,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6769,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u127 Z3049 127),(R Z7520 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1188,Z5959,Z1188,Z1188⟩,⟨Z2171,Z6980,Z2171,Z2171⟩,⟨Z3317,Z7748,Z3317,Z3317⟩⟩,⟨⟨Z366,(R Z5109 u90 90),Z366,Z366⟩,⟨Z1393,Z6190,Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z7111,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R (R Z5344 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6571,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 Z2852 127),Z7270,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z5539 u90 90) u120 120),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z1927 38),Z6821,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z3115 116),(R Z7566 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z4798 u22 22) u86 86),Z179,Z179⟩,⟨Z1260,Z6027,Z1260,Z1260⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7009,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3418⟩,⟨⟨Z406,Z5170,Z406,Z406⟩,⟨(R u12 Z1414 12),Z6291,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2576 113),Z7136,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3651⟩,⟨⟨(R u110 Z712 110),(R (R Z5371 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1644,Z6714,Z1644,Z1644⟩,⟨(R u113 Z2946 113),Z7332,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3992⟩,⟨⟨Z966,(R Z5660 u120 120),Z966,Z966⟩,⟨Z2006,Z6861,Z2006,Z2006⟩,⟨Z3195,Z7604,Z3195,Z3195⟩,(R Z4404 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4622,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1010,Z5821,Z1010,Z1010⟩,⟨Z2104,Z6907,Z2104,Z2104⟩,⟨(R u63 Z3237 63),Z7667,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4882,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1301,Z6079,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7054 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3496⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5261,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1490,Z6402,Z1490,Z1490⟩,⟨(R u49 Z2719 49),(R Z7206 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3726⟩,⟨⟨(R u79 Z752 79),(R (R Z5417 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z6748,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3005,(R Z7494 u88 88),Z3005,Z3005⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R Z5851 u120 120),Z1130,Z1130⟩,⟨(R u44 Z2140 44),Z6959,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3265 63),Z7716,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5077 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z6139,Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7096,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3566⟩,⟨⟨(R u12 Z579 12),(R (R Z5325 u22 22) u86 86),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1516,Z6531,Z1516,Z1516⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7236,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5506 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1857 100),(R Z6795 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u127 Z3057 127),(R Z7529 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4777,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R Z5974 u88 88),Z1192,Z1192⟩,⟨(R u110 Z2181 110),Z6984,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3327,Z7758,Z3327,Z3327⟩⟩,⟨⟨Z377,Z5131,Z377,Z377⟩,⟨(R u12 Z1397 12),Z6207,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2548 49),Z7118,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3619⟩,⟨⟨Z683,(R (R Z5350 u22 22) u86 86),Z683,Z683⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6603,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2881 u52 52),Z7292,(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3875⟩,⟨⟨Z922,(R Z5561 u90 90),Z922,Z922⟩,⟨(R u38 Z1934 38),Z6829,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3140 63),Z7576,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z4807,Z194,Z194⟩,⟨(R Z1283 u90 90),Z6035,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2318 u46 46),Z7020,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3451⟩,⟨⟨(R u65 Z434 65),Z5178,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1438,Z6310,Z1438,Z1438⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7151,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3670⟩,⟨⟨(R u110 Z717 110),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1655,Z6720,Z1655,Z1655⟩,⟨(R u113 Z2955 113),Z7361,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4018⟩,⟨⟨Z971,Z5726,Z971,Z971⟩,⟨(R Z2025 u111 111),Z6884,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3203 u46 46),Z7617,(R Z3203 u46 46),(R Z3203 u46 46)⟩,Z4442⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z978,(R Z5735 u120 120),Z978,Z978⟩,⟨(R u38 Z2033 38),Z6891,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3216,Z7642,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4823 u90 90) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,Z6050,Z1290,Z1290⟩,⟨(R u110 Z2330 110),(R Z7039 u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),(R (R Z5197 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1445 u76 76),Z6347,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2636 113),(R Z7174 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3684⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2977,Z7412,Z2977,Z2977⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z5827,Z1037,Z1037⟩,⟨Z2110,Z6915,Z2110,Z2110⟩,⟨(R u127 Z3248 127),Z7687,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4889,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1306,Z6106,Z1306,Z1306⟩,⟨(R u112 (R u110 Z2496 110) 112),Z7070,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3510⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5292,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1497,Z6450,Z1497,Z1497⟩,⟨(R u113 Z2738 113),Z7216,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R u15 Z761 15),(R (R Z5428 u90 90) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z6754,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z3015 u90 90),(R Z7503 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4724 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,(R Z5861 u120 120),Z1171,Z1171⟩,⟨(R u44 Z2151 44),Z6969,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3273 63),Z7734,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z6166,Z1376,Z1376⟩,⟨(R u113 Z2532 113),Z7101,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3589⟩,⟨⟨Z618,(R (R (R Z5332 u22 22) u86 86) u90 90),Z618,Z618⟩,⟨Z1530,Z6543,Z1530,Z1530⟩,⟨(R u63 Z2814 63),Z7246,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6806,Z1897,Z1897⟩,⟨(R u44 Z3087 44),(R Z7540 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4788 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1203 u22 22),Z5991,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6993,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3359,Z7801,Z3359,Z3359⟩⟩,⟨⟨Z392,(R Z5145 u120 120),Z392,Z392⟩,⟨(R u12 Z1406 12),(R Z6238 u88 88),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7126,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3639⟩,⟨⟨(R Z695 u46 46),(R (R Z5361 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6647,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2920 49),(R Z7311 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨Z941,(R Z5572 u90 90),Z941,Z941⟩,⟨(R (R u38 Z1946 38) u46 46),Z6837,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u127 Z3162 127),Z7588,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,(R Z5740 u120 120),Z987,Z987⟩,⟨(R (R Z2055 u36 36) u48 48),Z6895,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u110 Z3222 110),Z7646,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u65 Z232 65),Z4853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,Z6062,Z1294,Z1294⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7043,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3465⟩,⟨⟨Z459,(R (R Z5203 u22 22) u86 86),Z459,Z459⟩,⟨Z1454,(R Z6358 u88 88),Z1454,Z1454⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7181,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3697⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6736,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2986,Z7443,Z2986,Z2986⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R Z5835 u120 120),Z1063,Z1063⟩,⟨Z2131,(R Z6947 u88 88),Z2131,Z2131⟩,⟨(R u127 Z3253 127),Z7691,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z300,(R Z4895 u120 120),Z300,Z300⟩,⟨Z1341,Z6122,Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R Z7084 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3525⟩,⟨⟨(R u15 Z531 15),(R (R Z5314 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z6463,Z1503,Z1503⟩,⟨(R u113 Z2745 113),Z7221,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨(R u79 Z786 79),Z5462,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R Z6765 u88 88),Z1817,Z1817⟩,⟨(R u63 Z3025 63),(R Z7511 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),Z5915,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2168 110),Z6974,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7742,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z356,(R Z5103 u90 90),Z356,Z356⟩,⟨Z1389,(R Z6178 u88 88),Z1389,Z1389⟩,⟨(R u113 Z2536 113),Z7108,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3602⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),Z6563,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 Z2847 127),Z7255,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3859⟩,⟨⟨(R Z887 u22 22),(R Z5534 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1920 u102 102),Z6817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z3106 116),(R Z7550 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4794 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1248,Z6007,Z1248,Z1248⟩,⟨(R Z2241 u111 111),Z7000,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3397,Z7832,Z3397,Z3397⟩⟩,⟨⟨(R Z403 u88 88),Z5166,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u12 Z1411 12),Z6255,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u113 Z2573 113),Z7130,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3645⟩,⟨⟨Z705,(R (R Z5367 u22 22) u86 86),Z705,Z705⟩,⟨Z1629,Z6671,Z1629,Z1629⟩,⟨(R u49 Z2932 49),Z7321,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3980⟩,⟨⟨Z961,Z5606,Z961,Z961⟩,⟨Z2001,Z6842,Z2001,Z2001⟩,⟨(R u127 Z3166 127),Z7595,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4370 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4542 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,Z5817,Z1004,Z1004⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6904,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u63 Z3233 63),Z7658,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4877,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z6071,Z1298,Z1298⟩,⟨(R u112 (R u110 Z2390 110) 112),Z7047,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3491⟩,⟨⟨Z478,(R Z5222 u90 90),Z478,Z478⟩,⟨Z1480,(R Z6375 u88 88),Z1480,Z1480⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7203 u88 88),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3704⟩,⟨⟨(R u79 Z748 79),(R (R Z5411 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),Z6741,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2994,(R Z7490 u88 88),Z2994,Z2994⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4676,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z5840 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2136,(R Z6952 u88 88),Z2136,Z2136⟩,⟨(R u127 Z3259 127),Z7705,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1356,Z6131,Z1356,Z1356⟩,⟨(R u49 Z2524 49),(R Z7093 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3555⟩,⟨⟨(R u79 Z556 79),(R (R Z5320 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,Z6495,Z1510,Z1510⟩,⟨(R Z2775 u22 22),Z7228,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3828⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5487,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u100 Z1851 100),Z6777,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z3050 127),(R Z7521 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4765 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1189,Z5962,Z1189,Z1189⟩,⟨Z2172,Z6981,Z2172,Z2172⟩,⟨Z3318,Z7752,Z3318,Z3318⟩⟩,⟨⟨Z369,(R (R Z5112 u90 90) u120 120),Z369,Z369⟩,⟨Z1394,Z6194,Z1394,Z1394⟩,⟨Z2541,Z7112,Z2541,Z2541⟩,Z3616⟩,⟨⟨(R u79 Z660 79),(R (R Z5345 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,Z6575,Z1553,Z1553⟩,⟨(R Z2855 u120 120),Z7276,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3868⟩,⟨⟨(R Z914 u90 90),(R Z5540 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1928 38),Z6822,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z3120 u108 108),Z7567,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4304 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4799 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1273,Z6030,Z1273,Z1273⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z7010,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3432⟩,⟨⟨(R u1 Z414 1),Z5172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,(R Z6294 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2577 113),Z7144,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3661⟩,⟨⟨Z714,(R (R Z5372 u22 22) u86 86),Z714,Z714⟩,⟨Z1645,(R Z6717 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2947 113),Z7343,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3998⟩,⟨⟨Z967,Z5662,Z967,Z967⟩,⟨Z2007,Z6862,Z2007,Z2007⟩,⟨(R Z3198 u46 46),Z7606,(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R Z4420 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4624,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1011 116),Z5822,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2105,Z6908,Z2105,Z2105⟩,⟨(R u63 Z3238 63),Z7671,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z275,Z4883,Z275,Z275⟩,⟨Z1302,Z6095,Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3498⟩,⟨⟨(R Z507 u76 76),Z5285,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1492,Z6406,Z1492,Z1492⟩,⟨(R u113 Z2727 113),(R Z7208 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3729⟩,⟨⟨(R u79 Z754 79),(R Z5418 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z6750 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3008,(R Z7499 u88 88),Z3008,Z3008⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4700 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R Z5854 u120 120),Z1141,Z1141⟩,⟨Z2144,Z6960,Z2144,Z2144⟩,⟨(R u63 Z3266 63),Z7717,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5080 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z6143,Z1369,Z1369⟩,⟨(R u113 Z2528 113),Z7097,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3572⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5326 u22 22) u86 86),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1519,Z6535,Z1519,Z1519⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7237,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6796 u88 88),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u127 Z3061 127),(R Z7530 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4784 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z5978,Z1199,Z1199⟩,⟨Z2182,Z6985,Z2182,Z2182⟩,⟨Z3351,Z7768,Z3351,Z3351⟩⟩,⟨⟨Z378,(R Z5135 u120 120),Z378,Z378⟩,⟨Z1398,Z6210,Z1398,Z1398⟩,⟨(R u49 Z2549 49),Z7119,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3620⟩,⟨⟨Z688,(R (R Z5351 u22 22) u86 86),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2882 u52 52),(R Z7307 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3878⟩,⟨⟨Z934,(R Z5565 u90 90),Z934,Z934⟩,⟨(R u38 Z1936 38),Z6830,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3151 127),Z7577,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z6039,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2319 u46 46),Z7021,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3452⟩,⟨⟨(R u65 Z437 65),(R (R Z5193 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6311,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7152,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3675⟩,⟨⟨Z718,(R (R Z5395 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1656 u88 88),Z6721,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2956 113),Z7371,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4020⟩,⟨⟨Z972,Z5727,Z972,Z972⟩,⟨(R Z2027 u111 111),(R Z6887 u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3210,Z7622,Z3210,Z3210⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4466,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,Z5736,Z981,Z981⟩,⟨(R u38 Z2034 38),Z6892,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3218,Z7643,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z225 65),Z4827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,Z6054,Z1291,Z1291⟩,⟨(R Z2347 u111 111),Z7040,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3460⟩,⟨⟨(R u65 Z449 65),(R (R Z5200 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6350 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z7176,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3686⟩,⟨⟨(R u15 Z734 15),(R (R Z5401 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6731,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2978,Z7413,Z2978,Z2978⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4646,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1045 u22 22),(R Z5829 u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2112,Z6916,Z2112,Z2112⟩,⟨(R u127 Z3249 127),Z7688,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4891 u120 120),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1307,Z6110,Z1307,Z1307⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z7081,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,Z3517⟩,⟨⟨Z512,(R Z5295 u120 120),Z512,Z512⟩,⟨Z1499,Z6454,Z1499,Z1499⟩,⟨(R u113 Z2739 113),Z7217,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5430 u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u100 Z1797 100),Z6757,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z3016 u90 90),(R Z7504 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4732,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1174,Z5862,Z1174,Z1174⟩,⟨(R u44 Z2152 44),Z6970,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3291 127),Z7739,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5086 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,Z6167,Z1381,Z1381⟩,⟨(R u113 Z2533 113),Z7105,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3591⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z6546,Z1542,Z1542⟩,⟨(R u63 Z2815 63),Z7247,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z6808,Z1911,Z1911⟩,⟨(R Z3093 u52 52),(R Z7544 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩,(R (R Z4286 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z4791 u22 22) u86 86),Z141,Z141⟩,⟨Z1235,Z5995,Z1235,Z1235⟩,⟨(R (R Z2237 u108 108) u111 111),Z6994,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3375,Z7806,Z3375,Z3375⟩⟩,⟨⟨Z394,Z5146,Z394,Z394⟩,⟨Z1407,Z6242,Z1407,Z1407⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7127,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3641⟩,⟨⟨(R Z696 u46 46),(R (R Z5362 u22 22) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1606,Z6651,Z1606,Z1606⟩,⟨(R u49 Z2921 49),(R Z7313 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3883⟩,⟨⟨Z948,(R Z5580 u90 90),Z948,Z948⟩,⟨Z1977,Z6838,Z1977,Z1977⟩,⟨(R u127 Z3163 127),Z7589,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z996 u52 52),Z5741,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6899,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R u110 Z3223 110),Z7650,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4856 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1295,Z6063,Z1295,Z1295⟩,⟨(R u110 Z2381 110),Z7044,(R u110 Z2381 110),(R u110 Z2381 110)⟩,Z3467⟩,⟨⟨(R u12 Z471 12),(R (R (R Z5205 u22 22) u86 86) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1470,(R Z6362 u88 88),Z1470,Z1470⟩,⟨(R u116 Z2688 116),Z7191,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3699⟩,⟨⟨(R u79 Z744 79),(R (R Z5407 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6737,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2989,Z7446,Z2989,Z2989⟩,(R (R Z4128 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4664 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R Z5836 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2133,(R Z6948 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3254 127),Z7695,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4901 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z6123,Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R Z7085 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3546⟩,⟨⟨(R u79 Z550 79),(R (R Z5315 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z6467,Z1504,Z1504⟩,⟨Z2753,Z7225,Z2753,Z2753⟩,Z3813⟩,⟨⟨(R u79 Z787 79),Z5481,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1845 100),Z6767,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z3037 63),(R Z7512 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1180 u88 88),Z5955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2169 110),Z6975,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3297 127),Z7746,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z359,(R Z5104 u90 90),Z359,Z359⟩,⟨Z1390,Z6182,Z1390,Z1390⟩,⟨(R u113 Z2537 113),Z7109,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),Z6566,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 Z2849 127),Z7256,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨Z888,(R Z5535 u90 90),Z888,Z888⟩,⟨(R Z1922 u102 102),Z6818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z3108 116),(R Z7551 u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4796 u22 22) u86 86) u120 120),Z173,Z173⟩,⟨Z1256,Z6023,Z1256,Z1256⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7001,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3399,Z7842,Z3399,Z3399⟩⟩,⟨⟨(R Z404 u88 88),Z5167,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1412,Z6267,Z1412,Z1412⟩,⟨(R u113 Z2574 113),Z7131,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3647⟩,⟨⟨(R u110 Z706 110),(R (R Z5368 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1630,Z6711,Z1630,Z1630⟩,⟨(R u113 Z2940 113),Z7322,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z964,Z5627,Z964,Z964⟩,⟨Z2002,Z6846,Z2002,Z2002⟩,⟨Z3177,Z7596,Z3177,Z3177⟩,(R Z4396 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1005 116),Z5818,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2083,Z6905,Z2083,Z2083⟩,⟨(R u63 Z3234 63),Z7660,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z247,Z4878,Z247,Z247⟩,⟨Z1299,Z6075,Z1299,Z1299⟩,⟨(R u110 Z2393 110),Z7051,(R u110 Z2393 110),(R u110 Z2393 110)⟩,Z3493⟩,⟨⟨Z484,(R Z5223 u90 90),Z484,Z484⟩,⟨Z1481,(R Z6394 u88 88),Z1481,Z1481⟩,⟨Z2700,(R Z7204 u88 88),Z2700,Z2700⟩,Z3706⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1763 u102 102),Z6742,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z3002,(R Z7491 u88 88),Z3002,Z3002⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4682 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,Z5841,Z1075,Z1075⟩,⟨(R u44 Z2138 44),(R Z6957 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3261 127),Z7706,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5075 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z6134,Z1362,Z1362⟩,⟨(R u113 Z2525 113),(R Z7094 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3559⟩,⟨⟨(R u79 Z557 79),(R (R Z5322 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,Z6503,Z1512,Z1512⟩,⟨(R (R Z2800 u102 102) u120 120),Z7229,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3829⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5491 u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6793 u88 88),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z3051 127),(R Z7523 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4768 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z5966,Z1190,Z1190⟩,⟨(R u110 Z2179 110),Z6982,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3320,Z7753,Z3320,Z3320⟩⟩,⟨⟨Z372,(R Z5114 u90 90),Z372,Z372⟩,⟨Z1395,Z6195,Z1395,Z1395⟩,⟨(R u49 Z2546 49),Z7116,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3617⟩,⟨⟨Z669,(R (R Z5347 u22 22) u86 86),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6595,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2875,Z7277,Z2875,Z2875⟩,Z3873⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5541 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u38 Z1930 38),Z6827,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3127 63),Z7568,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4802,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1274,Z6031,Z1274,Z1274⟩,⟨Z2295,Z7014,Z2295,Z2295⟩,Z3433⟩,⟨⟨(R u1 Z415 1),(R Z5175 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,Z6298,Z1427,Z1427⟩,⟨(R u49 Z2610 49),Z7145,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3665⟩,⟨⟨(R u110 Z715 110),(R (R Z5390 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1653 u88 88),Z6718,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2952 113),Z7352,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4000⟩,⟨⟨Z969,Z5691,Z969,Z969⟩,⟨Z2015,Z6873,Z2015,Z2015⟩,⟨(R Z3200 u46 46),Z7610,(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4626,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1012 116),Z5823,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2107,Z6909,Z2107,Z2107⟩,⟨(R u63 Z3239 63),Z7672,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z284,(R Z4886 u120 120),Z284,Z284⟩,⟨Z1303,Z6098,Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3500⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5287,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1494,Z6410,Z1494,Z1494⟩,⟨(R u113 Z2731 113),(R Z7213 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5419 u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1788 u36 36),Z6751,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3012,(R Z7500 u88 88),Z3012,Z3012⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4704,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,Z5855,Z1142,Z1142⟩,⟨Z2145,Z6961,Z2145,Z2145⟩,⟨(R u63 Z3268 63),Z7722,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5081 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,Z6146,Z1370,Z1370⟩,⟨(R u113 Z2529 113),Z7098,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3574⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R Z1522 u22 22),Z6538,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7238,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6799 u88 88),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u127 Z3062 127),(R Z7532 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z5982,Z1200,Z1200⟩,⟨(R Z2186 u108 108),Z6986,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3352,Z7770,Z3352,Z3352⟩⟩,⟨⟨Z380,Z5137,Z380,Z380⟩,⟨(R u12 Z1400 12),Z6227,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2550 49),Z7120,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3632⟩,⟨⟨Z692,(R (R Z5352 u22 22) u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6623,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2883,(R Z7308 u88 88),Z2883,Z2883⟩,Z3879⟩,⟨⟨Z935,(R Z5566 u90 90),Z935,Z935⟩,⟨(R u38 Z1937 38),Z6831,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3152 127),Z7578,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4815 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z6042,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 Z2326 110),Z7025,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3454⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u90 90),Z6323,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7157,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3680⟩,⟨⟨(R u15 Z726 15),(R (R Z5396 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z6723,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2958 113),Z7381,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4022⟩,⟨⟨Z973,Z5730,Z973,Z973⟩,⟨(R Z2028 u111 111),Z6888,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3212,Z7632,Z3212,Z3212⟩,(R Z4458 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23777 ok23777)
