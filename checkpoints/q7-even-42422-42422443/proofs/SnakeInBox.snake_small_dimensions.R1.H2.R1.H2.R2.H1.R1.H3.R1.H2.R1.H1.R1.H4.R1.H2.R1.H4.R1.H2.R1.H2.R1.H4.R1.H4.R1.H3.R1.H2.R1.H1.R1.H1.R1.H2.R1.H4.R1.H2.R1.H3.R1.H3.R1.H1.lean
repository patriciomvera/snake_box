import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s24150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297915697060171284496) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 9298239990318203011150) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933445) (lf 990882084149395492) (lf 5704933445) (lf 5704933445)) (node (lf 68726792364093) (lf 120953527566416) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 92918464454789) (lf 1080959575597105176) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816619585683) (lf 107759119622212) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853205) (lf 91266445082662) (lf 14832853205) (lf 14832853205)) (lf 3260685)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 1423172670715281436) (lf 882780298319101960) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 62129454243881) (lf 1098986069003108400) (lf 62129454243881) (lf 62129454243881)) (lf 3342661)) (node (node (lf 1564833) (lf 138550948364346) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 76971183046668) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 101162049732664) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 12818571312) (lf 101166412513416) (lf 101166412513416)) (node (lf 134705007206611) (lf 882795692287361060) (lf 134705007206611) (lf 134705007206611)) (lf 1056879)) (node (node (lf 7453250302387237781643) (lf 1116998268757737496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 115455701016658) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181671584) (lf 846770195413827626) (lf 17181671584) (lf 17181671584)) (lf 3408159)) (node (node (lf 14429642899) (lf 8855364989270316662824) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 828737103596027912) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 120953259130928) (lf 16846250187) (lf 16846250187)) (lf 3162451)) (node (node (lf 12953329809) (lf 138552693194836) (lf 12953329809) (lf 12953329809)) (node (lf 6241787973) (lf 9002839847275296391180) (lf 6241787973) (lf 6241787973)) (node (lf 1135043461982863572) (lf 909830485801779260) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783718705078321192))) (node (node (node (lf 13221568645) (lf 9150512881256066826256) (lf 13221568645) (lf 13221568645)) (node (lf 12684927117) (lf 76972794044428) (lf 12684927117) (lf 12684927117)) (node (lf 8120885333) (lf 765703203366191142) (lf 8120885333) (lf 8120885333)) (lf 1153058960071049406)) (node (node (lf 9731956871) (lf 1135043453861691416) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023593) (lf 630578721870413832) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 828760191729549360) (lf 1990887) (lf 1990887)) (lf 3260715)) (node (node (lf 12550627475) (lf 105564793733166) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 945830694042075144) (lf 581699) (lf 581699)) (node (lf 16175194287) (lf 990889780731052082) (lf 16175194287) (lf 16175194287)) (lf 3293533)) (node (node (lf 1315106069256880132) (lf 8855301948771138011194) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813078204559) (lf 909804097791148044) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131113) (lf 990899676335702084) (lf 8121131113) (lf 8121131113)) (lf 1080969474624847936))) (node (node (node (lf 13355786375) (lf 864776894657298456) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 5369225264) (lf 35737416622121) (lf 35737416622121)) (node (lf 138003542139091) (lf 846767996659007526) (lf 138003542139091) (lf 138003542139091)) (lf 2105537)) (node (node (lf 82209907429036952849072140) (lf 7822257242551085383708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439015923739) (lf 6936723444023752441864) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 101162317971504) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 121508719763613) (lf 7896161322331974303790) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821735768159698950) (lf 738667311682322444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974510) (lf 882806687403638840) (lf 1974510) (lf 1974510)) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 9150666030031676768320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 7231871364596804927524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332411) (lf 108858899759174) (lf 8255332411) (lf 8255332411)) (lf 1116971880478343184)))) (node (node (node (node (lf 90119) (lf 7822203192758487072784) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 9150548947436481200212) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158341) (lf 7453286336677250744356) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 9003002015344788996178) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 756683911430455428) (lf 13825064984) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837769598262853778) (lf 108858899685446) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733455517) (lf 990883184466690086) (lf 121510733455517) (lf 121510733455517)) (lf 3490065)) (node (node (lf 5704491033) (lf 131952670539816) (lf 5704491033) (lf 5704491033)) (node (lf 12685107357) (lf 74773770403848) (lf 12685107357) (lf 12685107357)) (node (lf 13282196226605860044900) (lf 111056043720752) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260743)) (node (node (lf 1237135) (lf 119859653066816) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 76973062094860) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681428) (lf 9003002001051137835064) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539325))) (node (node (node (lf 872488965) (lf 8855256889685120040976) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 765686709819359240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120960574963908) (lf 909817291662245924) (lf 120960574963908) (lf 120960574963908)) (lf 1007711)) (node (node (lf 9887580933094851559428) (lf 981897974504865816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925158) (lf 120953527591004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 882798992432857130) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 204823) (lf 8855392010868080934952) (lf 204823) (lf 204823)) (node (lf 96716463925156082222497824) (lf 846751502105542664) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68727060930667) (lf 134148204068912) (lf 68727060930667) (lf 68727060930667)) (lf 3342675)) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (node (lf 6241787917) (lf 846753703007846412) (lf 6241787917) (lf 6241787917)) (node (lf 8121147447) (lf 945859282820808764) (lf 8121147447) (lf 8121147447)) (lf 1080959579020197934))) (node (node (node (lf 1105927) (lf 9150539902853831098384) (lf 1105927) (lf 1105927)) (node (lf 12617859212) (lf 891802892548751396) (lf 12617859212) (lf 12617859212)) (node (lf 189124053745748) (lf 91264834207782) (lf 189124053745748) (lf 189124053745748)) (lf 8658034801)) (node (node (lf 13892706443) (lf 9297915703657241051164) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719529) (lf 6789140484234552836104) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 990889780730806320) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 8043618171440365453450) (lf 136351119769646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1098953083654373384) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 990889781804892210) (lf 16040911023) (lf 16040911023)) (lf 3195235)) (node (node (lf 1368103) (lf 8043708263219759530048) (lf 1368103) (lf 1368103)) (node (lf 130855776862350) (lf 76972793921548) (lf 130855776862350) (lf 130855776862350)) (node (lf 113643749955258445950943288) (lf 8117513256112264724548) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1080981569252753494))) (node (node (node (lf 13356032135) (lf 1080949679992307736) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 7248535600) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003407855771) (lf 8117450189224807006246) (lf 138003407855771) (lf 138003407855771)) (lf 3219847)) (node (node (lf 88520417976457) (lf 7896134290838605381660) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001394393243) (lf 7748380183268449107976) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369543845) (lf 909830483788398640) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 990895282853224602) (lf 9150666020136072118318) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14430036103) (lf 747674509326467084) (lf 14430036103) (lf 14430036103)) (node (lf 1990771) (lf 882806689282687032) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 31338833174565) (lf 8043735292514105196622) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 765702099828031524) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599003) (lf 111057922818122) (lf 16980599003) (lf 16980599003)) (lf 6862891436130552741904)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297942718657935556624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 9298276022413756923988) (lf 101716168335525) (lf 101716168335525)) (node (lf 761941) (lf 7231952429390097743908) (lf 761941) (lf 761941)) (node (lf 141304224719069) (lf 1098999263142936668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5033517067) (lf 16643981336) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 111057654505546) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 1098969576329019430) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 1243039678253383684) (lf 9150404808059149271080) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 16980091037) (lf 801715505831755784) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044840) (lf 1098989367538040880) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359055)) (node (node (lf 2214830097) (lf 116562057658446) (lf 2214830097) (lf 2214830097)) (node (lf 7315529803) (lf 9002812825677532119052) (lf 7315529803) (lf 7315529803)) (node (lf 139104933028083) (lf 882808886426894396) (lf 139104933028083) (lf 139104933028083)) (lf 10939924496))) (node (node (node (lf 106501) (lf 7822284257551779889168) (lf 106501) (lf 106501)) (node (lf 15772016811) (lf 74773770788872) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 1098968476817162276) (lf 1761367) (lf 1761367)) (lf 2105595)) (node (node (lf 10537279629) (lf 1080980466318344216) (lf 10537279629) (lf 10537279629)) (node (lf 1515577) (lf 134148204101727) (lf 1515577) (lf 1515577)) (node (lf 942115) (lf 909820590197129258) (lf 942115) (lf 942115)) (lf 3326245)) (node (node (lf 3825410057) (lf 8855401018067335692328) (lf 3825410057) (lf 3825410057)) (node (lf 106115557171361) (lf 9002857859474782650376) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314408036) (lf 9002857882564526833714) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3227993)) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (node (lf 7315431437) (lf 882782499758440460) (lf 7315431437) (lf 7315431437)) (node (lf 16712130775) (lf 9003002003250161090620) (lf 16712130775) (lf 16712130775)) (lf 16107462768))) (node (node (node (lf 4764803079) (lf 9150548910053085855760) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 90166933577764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 189124053729304) (lf 1098969576328527910) (lf 189124053729304) (lf 189124053729304)) (lf 17249050865)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (node (lf 105565532897448) (lf 738665111048454152) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315726437) (lf 846777889042399280) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 4093878285) (lf 7822284274044454305838) (lf 4093878285) (lf 4093878285)) (node (lf 11953940565910645915652) (lf 990866692060708872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722695729) (lf 7231970454783723536440) (lf 62129722695729) (lf 62129722695729)) (lf 3228009)) (node (node (lf 100617059377319) (lf 7896161332227578953792) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 945832894810177548) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315284664) (lf 107759388131396) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 756683904919994384))) (node (node (node (lf 9739988966106397196292) (lf 927833887449874456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695639569) (lf 101162049855544) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810525) (lf 7453376409769309945894) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 87970662170760) (lf 8855392004271011168284) (lf 87970662170760) (lf 87970662170760)) (node (lf 9224227824150620029082) (lf 9002758780282980319240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 103361072824368) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 270351) (lf 116560447045686) (lf 270351) (lf 270351)) (node (lf 13356277897) (lf 765688907835981836) (lf 13356277897) (lf 13356277897)) (node (lf 16577896691) (lf 891813888537444408) (lf 16577896691) (lf 16577896691)) (lf 3195253)) (node (node (lf 26940786663433) (lf 8043744299713359953998) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410953375891) (lf 801730896981262372) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 990902975675990090) (lf 16846250203) (lf 16846250203)) (lf 8855139796094808195088)))) (node (node (node (node (lf 1335429) (lf 113259361976336) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 9150666042126304673878) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241820741) (lf 828752498637864996) (lf 6241820741) (lf 6241820741)) (lf 1153060609606975676)) (node (node (lf 13624254603) (lf 1116992771199516696) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 120952655151184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 93465468076074) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 3691192343) (lf 8855301938875533361192) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 9002812823478508863496) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 7248412720) (lf 7315742763) (lf 7315742763)) (lf 3178833)) (node (node (lf 4362346513) (lf 138552290541646) (lf 4362346513) (lf 4362346513)) (node (lf 5033730061) (lf 828739302619283468) (lf 5033730061) (lf 5033730061)) (node (lf 139104933028053) (lf 9002893916859104002108) (lf 139104933028053) (lf 139104933028053)) (lf 1080953530431176720))) (node (node (node (lf 565253) (lf 9298023783451228373008) (lf 565253) (lf 565253)) (node (lf 8633913991695749628042) (lf 738667311078342668) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211594469526) (lf 90167202086948) (lf 118211594469526) (lf 118211594469526)) (lf 2056439)) (node (node (lf 3154255887) (lf 1080981565829988376) (lf 3154255887) (lf 3154255887)) (node (lf 31339772715033) (lf 6936606350433440595976) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 945849387484594218) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 10537361555) (lf 9150666016837537234984) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 882780301003620360) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 9002902918560800620594) (lf 7449731119) (lf 7449731119)) (lf 3359067)) (node (node (lf 1315073083908046852) (lf 8855364996966898057270) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1695823) (lf 909804095912099852) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 909834882237677636) (lf 16577781975) (lf 16577781975)) (lf 16644595832))) (node (node (node (lf 4765048839) (lf 9298275985030361579536) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 91266713378854) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961242) (lf 828753597881057318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105593)) (node (node (lf 44533509398537) (lf 117658213859356) (lf 44533509398537) (lf 44533509398537)) (node (lf 136352328261800) (lf 9002749773083725561864) (lf 136352328261800) (lf 136352328261800)) (node (lf 7852630117) (lf 101160438923312) (lf 7852630117) (lf 7852630117)) (lf 3178809)) (node (node (lf 121506572230797) (lf 9298023799943902789678) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 738667307924226060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 111225898279995991999184944) (lf 846777891995222072) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3178861)) (node (node (lf 100617059360903) (lf 9298113881832055013440) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 1098955282677825548) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615731) (lf 909835983359918150) (lf 8389615731) (lf 8389615731)) (lf 927820693310210064))) (node (node (node (lf 9740061028098951421956) (lf 1134999473395925016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11216124835161333628944) (lf 909834883244310596) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8389369941) (lf 909818391173873702) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 679955) (lf 95668786282536) (lf 679955) (lf 679955)) (node (lf 35738222026781) (lf 765686710691774472) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 107757508788272) (lf 16577781959) (lf 16577781959)) (lf 3195205)) (node (node (lf 86441664369572614215221262) (lf 105565599039546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1605768) (lf 846753699786522636) (lf 1605768) (lf 1605768)) (node (lf 16577880275) (lf 909828287046959160) (lf 16577880275) (lf 16577880275)) (lf 3449251)) (node (node (lf 57727112241161) (lf 8855419053356566134862) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 891802890870849572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 1098989367538319434) (lf 2072701) (lf 2072701)) (lf 7600815242275805528080))))) (node (node (node (node (node (lf 155653) (lf 95667175669776) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 9298276019115222040654) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852433491) (lf 90166933192740) (lf 7852433491) (lf 7852433491)) (node (lf 114852675792889672658419804) (lf 7248609360) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9731907717) (lf 12214255640) (lf 9731907717) (lf 9731907717)) (node (lf 133603213631667) (lf 107759388057668) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353243) (lf 91266713518118) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 14161240211) (lf 102265856147496) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064114716) (lf 909801896485978120) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66527500754985) (lf 909835981346619440) (lf 66527500754985) (lf 66527500754985)) (lf 3162439)) (node (node (lf 1269911) (lf 113262583201856) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 945832893065068556) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 101162318168120) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (node (lf 101166412497032) (lf 630578720997998600) (lf 101166412497032) (lf 101166412497032)) (node (lf 134704470319301) (lf 882795693897973796) (lf 134704470319301) (lf 134704470319301)) (lf 1056863)) (node (node (lf 1155085) (lf 1135012667535654936) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 115455969452114) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181671584) (lf 846770195682263082) (lf 17181671584) (lf 17181671584)) (lf 3473695)) (node (node (lf 12282159239) (lf 9150512894450206359592) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 828737105206640648) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 120953527566384) (lf 16846250155) (lf 16846250155)) (lf 3195219)) (node (node (lf 1319057) (lf 119861129461846) (lf 1319057) (lf 1319057)) (node (lf 7315529797) (lf 7231970430594467725324) (lf 7315529797) (lf 7315529797)) (node (lf 1117027414004498644) (lf 909830486070214716) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 864783498371137576))) (node (node (node (lf 11074117765) (lf 9298086833846011674640) (lf 11074117765) (lf 11074117765)) (node (lf 103365502861452) (lf 76973062479884) (lf 103365502861452) (lf 103365502861452)) (node (lf 5839167513) (lf 828753594659766310) (lf 5839167513) (lf 5839167513)) (lf 2105473)) (node (node (lf 11745239183) (lf 92369446043676) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023577) (lf 6125057697579801018376) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 846774590507466800) (lf 1892515) (lf 1892515)) (lf 3309867)) (node (node (lf 14698111123) (lf 116559910174766) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 990866690986868744) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 97863514849330) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 11342749829) (lf 9150539925943575281722) (lf 11342749829) (lf 11342749829)) (node (lf 130855776895174) (lf 9002920912068589207564) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528306077753) (lf 107759119499332) (lf 66528306077753) (lf 66528306077753)) (lf 1135012670153392192))) (node (node (node (lf 11208351879) (lf 927827290380009496) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 6375997488) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733439131) (lf 7453367402570055188518) (lf 121510733439131) (lf 121510733439131)) (lf 3162371)) (node (node (lf 82209907429036952849072136) (lf 7822284264148849655836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949035) (lf 7231871349203642138632) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 1098979471933243440) (lf 6778560549) (lf 6778560549)) (lf 3178813)) (node (node (lf 121508719730829) (lf 8855392014166615818286) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430101703) (lf 738667311950757900) (lf 14430101703) (lf 14430101703)) (node (lf 17181843694) (lf 7748515317645549535288) (lf 17181843694) (lf 17181843694)) (lf 3375473)) (node (node (lf 8486322024707295297670) (lf 9298239982621621616704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 747687703466000420) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255135803) (lf 1098987168515063878) (lf 8255135803) (lf 8255135803)) (lf 1134986279256260624)))) (node (node (node (node (lf 155655) (lf 7895990169053459496976) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 9298122900026426048596) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704933445) (lf 801730898994544676) (lf 5704933445) (lf 5704933445)) (node (lf 114852675792886373586534460) (lf 115455969525842) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1138699) (lf 14227767320) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 1098987168514957382) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103053766813) (lf 990883184735125542) (lf 139103053766813) (lf 139103053766813)) (lf 3522833)) (node (node (lf 1243008891927805956) (lf 136350717116456) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 16980091067) (lf 74774038839304) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205487820840) (lf 990902974870536240) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511)) (node (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1098955282677366796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724918087124272316500) (lf 101162318364728) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3383707))) (node (node (node (lf 73733) (lf 7084387473004291375120) (lf 73733) (lf 73733)) (node (lf 10994736881380117200906) (lf 74773166424072) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134155184283858) (lf 909817291930681380) (lf 134155184283858) (lf 134155184283858)) (lf 974943)) (node (node (lf 9731940491) (lf 1080977167783411736) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925142) (lf 1098999263142862940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 882798992701292586) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 3825410057) (lf 9150539916047970631720) (lf 3825410057) (lf 3825410057)) (node (lf 96718788228421268288241696) (lf 8117414143935113560072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584194661) (lf 134148204101680) (lf 7584194661) (lf 7584194661)) (lf 3424599)) (node (node (lf 352291) (lf 131956025983066) (lf 352291) (lf 352291)) (node (lf 7315529741) (lf 7453367388276404027404) (lf 7315529741) (lf 7315529741)) (node (lf 7986667575) (lf 945859283089244220) (lf 7986667575) (lf 7986667575)) (lf 12886237248))) (node (node (node (lf 1006706695) (lf 9298113855443775946768) (lf 1006706695) (lf 1006706695)) (node (lf 12617810060) (lf 909817291058266148) (lf 12617810060) (lf 12617810060)) (node (lf 189121772027928) (lf 990883183661023270) (lf 189121772027928) (lf 189121772027928)) (lf 8658034753)) (node (node (lf 11745222791) (lf 95667980976156) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 6936714436824497684488) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 97863514603568) (lf 1990819) (lf 1990819)) (lf 3211569)) (node (node (lf 1286173) (lf 138550143057966) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 8117513223126915891208) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 9003001997752602951730) (lf 16040714415) (lf 16040714415)) (lf 3342691)) (node (node (lf 88859811120685952419553314) (lf 8855365002464456196160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071970524325265550) (lf 76973062357004) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905775554745) (lf 9002956971651933814852) (lf 136905775554745) (lf 136905775554745)) (lf 1080983768276009050))) (node (node (node (lf 1122313) (lf 11274616856) (lf 1122313) (lf 1122313)) (node (lf 62125695688721) (lf 134148203995184) (lf 62125695688721) (lf 62125695688721)) (node (lf 1126020867820241050) (lf 882796793409601574) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3285391)) (node (node (lf 720655664502898824) (lf 8043708243428550230044) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109995) (lf 8117315064743311228936) (lf 138001260109995) (lf 138001260109995)) (node (lf 134155788124324) (lf 103359462211632) (lf 134155788124324) (lf 134155788124324)) (lf 3408193)) (node (node (lf 8117414157133615939724) (lf 9298239972726016966702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503777927) (lf 747674510937079820) (lf 15503777927) (lf 15503777927)) (node (lf 7852679251) (lf 9002893914660080746552) (lf 7852679251) (lf 7852679251)) (lf 3506545)) (node (node (lf 22542605918217) (lf 8855392031758801862734) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 7231889378995314442276) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980598971) (lf 1098989367538090058) (lf 16980598971) (lf 16980598971)) (lf 7084252365015470014480)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 8855419057754612645974) (lf 92919941079177) (lf 92919941079177)) (node (lf 7852433477) (lf 7453313358275015016484) (lf 7852433477) (lf 7852433477)) (node (lf 141304224719037) (lf 1098999263142969436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9597722763) (lf 16912449560) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 111057922941002) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135028616763703452) (lf 882798990016774186) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293461)) (node (node (lf 1243039678521819140) (lf 7822257249148155150376) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 1135012671898730652) (lf 7748434226463977652232) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860028456) (lf 115454224498736) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3408207)) (node (node (lf 4362346525) (lf 119860592590926) (lf 4362346525) (lf 4362346525)) (node (lf 5436432397) (lf 7231952416195958210572) (lf 5436432397) (lf 5436432397)) (node (lf 136905641320661) (lf 8117450201319434911804) (lf 136905641320661) (lf 136905641320661)) (lf 864780748316999696))) (node (node (node (lf 2483134469) (lf 7896071233846752313360) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 74774038962184) (lf 12550758539) (lf 12550758539)) (node (lf 5839151175) (lf 945846088949710884) (lf 5839151175) (lf 5839151175)) (lf 2105591)) (node (node (lf 10537246853) (lf 1117009263874179096) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558569) (lf 6124949611188743929864) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 909820590465564714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 3959660571) (lf 9150548923247225389096) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 7453367386077380771848) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 882803388868755506) (lf 1957999) (lf 1957999)) (lf 3277145)) (node (node (lf 1400995) (lf 138555109113976) (lf 1400995) (lf 1400995)) (node (lf 7315628045) (lf 882782500026875916) (lf 7315628045) (lf 7315628045)) (node (lf 16712130743) (lf 103361341620284) (lf 16712130743) (lf 16712130743)) (lf 16643981347))) (node (node (node (lf 2617368583) (lf 9298122862643030704144) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 90167202013220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 7231925408891845099558) (lf 1794139) (lf 1794139)) (lf 2105597)) (node (node (lf 26939175837705) (lf 105563585773596) (lf 26939175837705) (lf 26939175837705)) (node (lf 136352328261814) (lf 8117306057544056471560) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852597349) (lf 882806686598234160) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 6241361933) (lf 7896071250339426730030) (lf 6241361933) (lf 6241361933)) (node (lf 15369674949) (lf 74774039298056) (lf 15369674949) (lf 15369674949)) (node (lf 62129722499121) (lf 7453331383668640809016) (lf 62129722499121) (lf 62129722499121)) (lf 3260777)) (node (node (lf 96218610196615) (lf 8043735284817523802176) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965201) (lf 990868890815528972) (lf 7583965201) (lf 7583965201)) (node (lf 136905708437688) (lf 1098986069003403332) (lf 136905708437688) (lf 136905708437688)) (lf 783705503086870544))) (node (node (node (lf 9740061023700435124228) (lf 981877083783626776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446929) (lf 882808887433527356) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369947) (lf 891803991053746214) (lf 8389369947) (lf 8389369947)) (lf 3211529)) (node (node (lf 87970662154376) (lf 9150539909450900865052) (lf 87970662154376) (lf 87970662154376)) (node (lf 9224227824150619963546) (lf 6936741458422261956616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 103361341259824) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 1622212) (lf 765688909446594572) (lf 1622212) (lf 1622212)) (node (lf 16846332147) (lf 909828285167910968) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 57727649128487) (lf 8855401038958056620110) (lf 57727649128487) (lf 57727649128487)) (node (lf 133605092909203) (lf 828752495148138532) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 990902975944425546) (lf 16846250171) (lf 16846250171)) (lf 6420223621556246741008)))) (node (node (node (node (lf 1138823) (lf 116557896908816) (lf 1138823) (lf 1138823)) (node (lf 101166412513444) (lf 9298239994716249522262) (lf 101166412513444) (lf 101166412513444)) (node (lf 7852499029) (lf 9002839860469435924516) (lf 7852499029) (lf 7852499029)) (lf 1153060609606779068)) (node (node (lf 13624270987) (lf 927847081589604376) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 6980100176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248788641) (lf 93465736511530) (lf 17248788641) (lf 17248788641)) (lf 3490077)) (node (node (lf 5838675991) (lf 9150449844055423057960) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 6936804508817045258248) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 134148203872304) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 10805813393) (lf 119860995244116) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 8117396131735627300876) (lf 7315628107) (lf 7315628107)) (node (lf 136905641205973) (lf 891816087292264508) (lf 136905641205973) (lf 136905641205973)) (lf 10940022812))) (node (node (node (lf 4630814725) (lf 7822347307946563190800) (lf 4630814725) (lf 4630814725)) (node (lf 12684976293) (lf 882782499154460684) (lf 12684976293) (lf 12684976293)) (node (lf 135254360342678) (lf 1098968476817358884) (lf 135254360342678) (lf 135254360342678)) (lf 2056431)) (node (node (lf 5301739535) (lf 1135024762163740696) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 630578719991365640) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 990885383758381098) (lf 1876163) (lf 1876163)) (lf 3457321)) (node (node (lf 10537361547) (lf 9298239969427482083368) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 909801896888844296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194347) (lf 909824986633027634) (lf 16175194347) (lf 16175194347)) (lf 3391835)) (node (node (lf 1315106069458231330) (lf 9150666024534118629430) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535523139655) (lf 7748542315054057996300) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781943) (lf 8117477227315245695044) (lf 16577781943) (lf 16577781943)) (lf 16912769148))) (node (node (node (lf 9597689991) (lf 756690501989793816) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 91266713640998) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357895706) (lf 828753598149492774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018049)) (node (node (lf 44533509529617) (lf 131951865233436) (lf 44533509529617) (lf 44533509529617)) (node (lf 1531963) (lf 6272640657369000624136) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 945857082320945200) (lf 7315693637) (lf 7315693637)) (lf 3277113)) (node (node (lf 121508719730843) (lf 7822347324439237607470) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027664488512300269574) (lf 6789140486433576091660) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 111225898279995991998988336) (lf 846777892263657528) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3244397)) (node (node (lf 6715398561535624495238) (lf 8043744292016778559552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438020456222141603906) (lf 1098955282677858316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615723) (lf 909835983628353606) (lf 8389615723) (lf 8389615723)) (lf 954842291477086224))) (node (node (node (lf 92918464454791) (lf 11677319192) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289668611578869858322) (lf 107758515519556) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241820701) (lf 909818391442309158) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 5570453523) (lf 7084333443002902364200) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 801715503818473480) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 990899676335603760) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 1319067) (lf 116560715481146) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 882782497342357516) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 9002920936257845018680) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 31339370061861) (lf 9150566958536455831630) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206032956583854226) (lf 909817289648767012) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366109) (lf 115455700910160) (lf 68727329366109) (lf 68727329366109)) (lf 7822176171160722800656))))) (node (node (node (node (node (lf 286725) (lf 6715398548333900709904) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 8043744303011894837332) (lf 57727112224777) (lf 57727112224777)) (node (lf 696403) (lf 90167201628196) (lf 696403) (lf 696403)) (node (lf 114852675792889672658419772) (lf 134148204068944) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11342520453) (lf 12482723864) (lf 11342520453) (lf 11342520453)) (node (lf 133602945163411) (lf 1098986069003329604) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853149) (lf 1098969576328790054) (lf 14832853149) (lf 14832853149)) (lf 3408145)) (node (node (lf 14161436819) (lf 105564391079976) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 74772159791112) (lf 12953559227) (lf 12953559227)) (node (lf 62129454227497) (lf 108857020432432) (lf 62129454227497) (lf 62129454227497)) (lf 3211591)) (node (node (lf 1269903) (lf 116561118134336) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 990868890009862156) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867093) (lf 1098979471933440056) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 138548129792016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 738665112055087112) (lf 1400875) (lf 1400875)) (node (lf 134705007206597) (lf 882795694166409252) (lf 134705007206597) (lf 134705007206597)) (lf 1007735)) (node (node (lf 15944059559947) (lf 954876376337989656) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968418983) (lf 1098993765584724050) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097312) (lf 7453367404769078444074) (lf 2097312) (lf 2097312)) (lf 3490079)) (node (node (lf 14429642887) (lf 9298086847040151207976) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 828737105475076104) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 1098999263142838320) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 1581217) (lf 131955757547606) (lf 1581217) (lf 1581217)) (node (lf 5436383245) (lf 846753701128798220) (lf 5436383245) (lf 5436383245)) (node (lf 1135041812513980628) (lf 103361072988220) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080956280485314600))) (node (node (node (lf 13221601413) (lf 7896161305839299887120) (lf 13221601413) (lf 13221601413)) (node (lf 12617859236) (lf 1098955282677751820) (lf 12617859236) (lf 12617859236)) (node (lf 8120885273) (lf 846767993437683750) (lf 8120885273) (lf 8120885273)) (lf 8658067569)) (node (node (lf 13892722831) (lf 7822176177757792567324) (lf 13892722831) (lf 13892722831)) (node (lf 66524279021593) (lf 738665108900970504) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 882803388063301680) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 12550627467) (lf 117659421818926) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 74773770665992) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 1098976173398556722) (lf 16040943791) (lf 16040943791)) (lf 3514795)) (node (node (lf 15369314469) (lf 9298113878533520130106) (lf 15369314469) (lf 15369314469)) (node (lf 113813011087502) (lf 945832893065330700) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121131065) (lf 107759387934788) (lf 8121131065) (lf 8121131065)) (lf 1080977171206242382))) (node (node (node (lf 13355835527) (lf 963856087935844376) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 120952655151152) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003542139083) (lf 882796791798988838) (lf 138003542139083) (lf 138003542139083)) (lf 3187075)) (node (node (lf 82209907429036952849055752) (lf 8855301932278463594524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 94905178124558541550600218) (lf 7453232278088559411208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547845) (lf 882808885621522480) (lf 16443547845) (lf 16443547845)) (lf 3277117)) (node (node (lf 846764701413228684) (lf 9150539919346505515054) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15503843527) (lf 747674507178983436) (lf 15503843527) (lf 15503843527)) (node (lf 17181843694) (lf 8117450199120411656248) (lf 17181843694) (lf 17181843694)) (lf 3408241)) (node (node (lf 1384489) (lf 9298276011418640646208) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 747687705076613156) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599027) (lf 945866977925791818) (lf 16980599027) (lf 16980599027)) (lf 6420169578360718196752)))) (node (node (node (node (lf 155659) (lf 8855220860888101011472) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 9150666041026793046100) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433491) (lf 8117369123332002562084) (lf 7852433491) (lf 7852433491)) (node (lf 139105067245789) (lf 1098993765584797778) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2885787659) (lf 14630469656) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 111057050402890) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16980353237) (lf 91266713714726) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 10182981046451145162756) (lf 138549740404776) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12953559197) (lf 1098953083654111240) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040680) (lf 111057654333488) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342663)) (node (node (lf 855771900466610318) (lf 136352327729216) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5436432453) (lf 801717704855011340) (lf 5436432453) (lf 5436432453)) (node (lf 13724936101522781798484) (lf 1098979471933669432) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 7822257235954015617040) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 828737104602660872) (lf 12550791339) (lf 12550791339)) (node (lf 134154714497220) (lf 90166933454884) (lf 134154714497220) (lf 134154714497220)) (lf 909407)) (node (node (lf 10537246859) (lf 1135020364117164056) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651826838) (lf 7248609375) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 7453376411968333201450) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 204809) (lf 9298113868637915480104) (lf 204809) (lf 204809)) (node (lf 96718788228421268288176160) (lf 846751503716155400) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8389533805) (lf 828760193340211250) (lf 8389533805) (lf 8389533805)) (lf 3178841)) (node (node (lf 417827) (lf 136354072559706) (lf 417827) (lf 417827)) (node (lf 7315628101) (lf 882782498147827724) (lf 7315628101) (lf 7315628101)) (node (lf 16712130803) (lf 990895279094595644) (lf 16712130803) (lf 16712130803)) (lf 13087801408))) (node (node (node (lf 1543577607) (lf 8043744265628499492880) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 90166329475108) (lf 1433647) (lf 1433647)) (node (lf 1549304248285167640) (lf 91266444820518) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 8657969217)) (node (node (lf 13892706439) (lf 8043564128240474112028) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297257) (lf 7231862342004387381256) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 97863783039024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337)) (node (node (lf 1946378253) (lf 7084369475098456277038) (lf 1946378253) (lf 1946378253)) (node (lf 1728707) (lf 945830695786921992) (lf 1728707) (lf 1728707)) (node (lf 8855513644349823500462) (lf 1098976173398753330) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857)) (node (node (lf 88859811084653856798556166) (lf 9150512907644345892928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 1098955282677628940) (lf 7583965263) (lf 7583965263)) (node (lf 141303956283577) (lf 990899677409542212) (lf 141303956283577) (lf 141303956283577)) (lf 1135039058432458864))) (node (node (node (lf 13745036271623) (lf 819747494782369816) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416572945) (lf 97862910869554) (lf 35737416572945) (lf 35737416572945)) (node (lf 1126020867820175514) (lf 882796793678037030) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293443)) (node (node (lf 79724123619464) (lf 9150512887853136592924) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010609527555859234970) (lf 747672311913824264) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 945859281344233520) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 990895282651873420) (lf 102266795671606) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127008023109831) (lf 747674511205515276) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 7453376419664914595896) (lf 7852679219) (lf 7852679219)) (lf 3539313)) (node (node (lf 57727112241189) (lf 9150539936938691559502) (lf 57727112241189) (lf 57727112241189)) (node (lf 133604958691475) (lf 765702101975515172) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315739) (lf 945866979402203210) (lf 16846315739) (lf 16846315739)) (lf 7822122127965194256400)))) (node (node (node (node (lf 1138821) (lf 102264245534736) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 9150566962934502342742) (lf 101716168335497) (lf 101716168335497)) (node (lf 696389) (lf 828752496758816804) (lf 696389) (lf 696389)) (node (lf 139104664395965) (lf 134148204101736) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403029131) (lf 864791188308672536) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 1098989367538212938) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 909820588183650346) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 1243039678521868292) (lf 8855274917277769089064) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 532543) (lf 8117369107938839773192) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 120952453726256) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 2214797329) (lf 131955220676686) (lf 2214797329) (lf 2214797329)) (node (lf 6241738821) (lf 7305739392490930634764) (lf 6241738821) (lf 6241738821)) (node (lf 139104664576213) (lf 882808888037507132) (lf 139104664576213) (lf 139104664576213)) (lf 954852740864573456))) (node (node (node (lf 4630618117) (lf 8855301925681393827856) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 74774039224328) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038389123694614) (lf 990882084955062308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105583)) (node (node (lf 702640716170477700) (lf 1135023662652096536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 630578717843881992) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 93465468338218) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 6107144219) (lf 9298122875837170237480) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 882780299124572168) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584211023) (lf 9002893911361545863218) (lf 7584211023) (lf 7584211023)) (lf 3293529)) (node (node (lf 1466531) (lf 8855301946572114755638) (lf 1466531) (lf 1466531)) (node (lf 12249124504285802479628) (lf 891789697402585100) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16577880279) (lf 1098981670956892220) (lf 16577880279) (lf 16577880279)) (lf 16644333688))) (node (node (node (lf 4764852231) (lf 9150666003643397701648) (lf 4764852231) (lf 4764852231)) (node (lf 96218744414351) (lf 91265841102886) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 9002812839971183280166) (lf 51133398278219) (lf 51133398278219)) (lf 17249050817)) (node (node (lf 44531361882121) (lf 113260167282716) (lf 44531361882121) (lf 44531361882121)) (node (lf 136351858475176) (lf 738665112659066888) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047258181) (lf 891813885987192880) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 6241624093) (lf 8855301942174068244526) (lf 6241624093) (lf 6241624093)) (node (lf 1026937276495052932) (lf 1098953083654569992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454063665) (lf 846777890384609336) (lf 62129454063665) (lf 62129454063665)) (lf 3309929)) (node (node (lf 127005338443943) (lf 8855392024062220468288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271052884099088) (lf 990868891083964428) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140754200477880) (lf 1098986069003436100) (lf 140754200477880) (lf 140754200477880)) (lf 9663873040))) (node (node (node (lf 9740061028098481635332) (lf 1080956277062172696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11216124835161333678120) (lf 103360469008444) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241869853) (lf 891803992932794406) (lf 6241869853) (lf 6241869853)) (lf 3227913)) (node (node (lf 1204243) (lf 9298113862040845713436) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 765686708812726280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 1098981670956531760) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 221199) (lf 136351656640566) (lf 221199) (lf 221199)) (node (lf 13289160840) (lf 765688909715030028) (lf 13289160840) (lf 13289160840)) (node (lf 16443662547) (lf 8117477220718175928376) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 31338833174537) (lf 9150548944137946316878) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 846766893926055972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846119099) (lf 111057923014730) (lf 16846119099) (lf 16846119099)) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 9298276023513268551766) (lf 92919873962120) (lf 92919873962120)) (node (lf 7852433477) (lf 846766896878944292) (lf 7852433477) (lf 7852433477)) (lf 1139548161054572732)) (node (node (lf 11476885643) (lf 963875879145439256) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 7248535632) (lf 101717107957927) (lf 101717107957927)) (node (lf 2097372) (lf 1098971775351783466) (lf 2097372) (lf 2097372)) (lf 3522845)) (node (node (lf 5838921751) (lf 9298023796645367906344) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 7231952413996934955016) (lf 1581247) (lf 1581247)) (node (lf 16040943819) (lf 115455700910128) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 12953329821) (lf 131955623329876) (lf 12953329821) (lf 12953329821)) (node (lf 6241738765) (lf 828739304229896204) (lf 6241738765) (lf 6241738765)) (node (lf 9298276040563618513108) (lf 909830484191166524) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 864780749122306076))) (node (node (node (lf 9463472261) (lf 7896134284241535614992) (lf 9463472261) (lf 9463472261)) (node (lf 11476967565) (lf 891789698409218060) (lf 11476967565) (lf 11476967565)) (node (lf 135254360244374) (lf 1098968476817391652) (lf 135254360244374) (lf 135254360244374)) (lf 2023663)) (node (node (lf 5301985295) (lf 1117024657037197336) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 8117197971152999383048) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 93465736970282) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 12550643867) (lf 100067235512366) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 909801898499457032) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 9002920932959310135346) (lf 16175194343) (lf 16175194343)) (lf 3490139)) (node (node (lf 10773348921001831055364) (lf 7822284280641524072506) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 8117477196528920117260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 909834883848290372) (lf 16577650871) (lf 16577650871)) (lf 1080966176089964602))) (node (node (node (lf 10134560903) (lf 783712100156669976) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 105015708942384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825607806998102042) (lf 846767994779959334) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105585)) (node (node (lf 82208726765350394861289480) (lf 136349911810076) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33539064487979) (lf 747672308155727880) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 990893079265738800) (lf 7315693605) (lf 7315693605)) (lf 3309881)) (node (node (lf 103914654638221) (lf 9150512897748741242926) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106338197510) (lf 7231862344203410636812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111225898279995991730552880) (lf 9002857885863061717048) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3260781)) (node (node (lf 8486322024707362447522) (lf 8855401031261475225664) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102157552558725185994768402) (lf 747687701318516772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 108858631127110) (lf 8389615707) (lf 8389615707)) (lf 963849490866044944))) (node (node (node (lf 9731907719) (lf 864786790262095896) (lf 9731907719) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 945863680263340100) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369885) (lf 945847186716491814) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 12013723795) (lf 7822203205952626606120) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 828737101985349640) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 107759119401008) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 1319063) (lf 131953878499386) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 891789696731316236) (lf 6107553867) (lf 6107553867)) (node (lf 16846315731) (lf 945857082321141816) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 26940786647049) (lf 9298140911126400680014) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 90165322580004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 115455969345616) (lf 68727329366077) (lf 68727329366077)) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 548869) (lf 7084333429808762830864) (lf 548869) (lf 548869)) (node (lf 31339370061833) (lf 8855401042256591503444) (lf 31339370061833) (lf 31339370061833)) (node (lf 6241820755) (lf 1098968476816900132) (lf 6241820755) (lf 6241820755)) (node (lf 114852675792889672658288700) (lf 134148204101712) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342585993) (lf 12885426200) (lf 11342585993) (lf 11342585993)) (node (lf 133603213598867) (lf 108858027147334) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766869) (lf 945847188461338662) (lf 139103053766869) (lf 139103053766869)) (lf 3457297)) (node (node (lf 945853788618670227) (lf 116559507521576) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139101174472891) (lf 990866690986606600) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642281) (lf 108858899480624) (lf 66528037642281) (lf 66528037642281)) (lf 3227975)) (node (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 76972793659404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389332) (lf 990893080339775544) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506557))) (node (node (node (lf 1089541) (lf 7084369458605781860368) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 747672311309844488) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1098999269653364932) (lf 909817290051633188) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1007727)) (node (node (lf 1946296333) (lf 963883575726948376) (lf 1946296333) (lf 1946296333)) (node (lf 7010591510958326464662) (lf 120953259155548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 882798990822244394) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 14429905047) (lf 7896161319033439420456) (lf 14429905047) (lf 14429905047)) (node (lf 35738222010417) (lf 7231970428395444469768) (lf 35738222010417) (lf 35738222010417)) (node (lf 1126030764498567338) (lf 7248609328) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293523)) (node (node (lf 303139) (lf 136353804124246) (lf 303139) (lf 303139)) (node (lf 7315628113) (lf 846753702739410956) (lf 7315628113) (lf 7315628113)) (node (lf 1135043461982748884) (lf 103361341423676) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 11678277678))) (node (node (node (lf 13221798021) (lf 8855391997673941401616) (lf 13221798021) (lf 13221798021)) (node (lf 11409850508) (lf 90164181729316) (lf 11409850508) (lf 11409850508)) (node (lf 8120868889) (lf 882796790993518630) (lf 8120868889) (lf 8120868889)) (lf 8658067521)) (node (node (lf 11745222795) (lf 8855193845887406506012) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750265880) (lf 6567779555349635563528) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925283) (lf 97861903990832) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 14698373275) (lf 131953073193006) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 74774039101448) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 9002956961756329164850) (lf 16040911055) (lf 16040911055)) (lf 3162467)) (node (node (lf 1026913085091496068) (lf 7822347334334842257472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130855776895118) (lf 990868890010124300) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121032761) (lf 1098986069003206724) (lf 8121032761) (lf 8121032761)) (lf 1135020366734786638))) (node (node (node (lf 11208417415) (lf 981870486713761816) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 6980100144) (lf 35737416622097) (lf 35737416622097)) (node (lf 138003542139035) (lf 7748515307749944885286) (lf 138003542139035) (lf 138003542139035)) (lf 3195139)) (node (node (lf 79724190736521) (lf 7822347314543632957468) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399583387) (lf 747672310303211528) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547813) (lf 891816085010481200) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 990879889489084556) (lf 8855401021365870575662) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503909063) (lf 7231871351402665394188) (lf 15503909063) (lf 15503909063)) (node (lf 2097393) (lf 882806689014251576) (lf 2097393) (lf 2097393)) (lf 3457393)) (node (node (lf 26940786663461) (lf 7896161339924160348238) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 747687705345048612) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599019) (lf 111057654382666) (lf 16980599019) (lf 16980599019)) (lf 85771570872336)))) (node (node (node (node (lf 286739) (lf 9150368766067990708240) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582280) (lf 9298239993616737894484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7852499029) (lf 9002812838871671652388) (lf 7852499029) (lf 7852499029)) (node (lf 139105067245757) (lf 120953527664732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2885902347) (lf 16107044888) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376418857106) (lf 111063493050442) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14832803997) (lf 1098969576328986662) (lf 14832803997) (lf 14832803997)) (lf 3195157)) (node (node (lf 1243039678521868306) (lf 7084369471799921393704) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 16980123837) (lf 7453286321284087955464) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 111057922768944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391821)) (node (node (lf 2214830105) (lf 138551351017536) (lf 2214830105) (lf 2214830105)) (node (lf 6241787979) (lf 801717706734059532) (lf 6241787979) (lf 6241787979)) (node (lf 13724936103172250566740) (lf 7453367414664683094076) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 702640711203520528))) (node (node (node (lf 4630585349) (lf 8855274904083629555728) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 74773166686216) (lf 11745452171) (lf 11745452171)) (node (lf 134155184283844) (lf 90167201890340) (lf 134155184283844) (lf 134155184283844)) (lf 115457138689183988937637950)) (node (node (lf 9731940485) (lf 963886874261880856) (lf 9731940485) (lf 9731940485)) (node (lf 9076653868811560468630) (lf 134148204068959) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 909820588586516522) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 466969) (lf 8043744278822639026216) (lf 466969) (lf 466969)) (node (lf 96718788228421268019740704) (lf 846751503984590856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8389501029) (lf 9002839868166017318962) (lf 8389501029) (lf 8389501029)) (lf 3211609)) (node (node (lf 1351843) (lf 136355548954736) (lf 1351843) (lf 1351843)) (node (lf 6241689613) (lf 8117450174931155845132) (lf 6241689613) (lf 6241689613)) (node (lf 16712130791) (lf 990895279363031100) (lf 16712130791) (lf 16712130791)) (lf 13825761358))) (node (node (node (lf 2617319431) (lf 8855401004873196158992) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 990882084351082532) (lf 26941189349415) (lf 26941189349415)) (node (lf 1549304248285167640) (lf 91266713255974) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 17249050873)) (node (node (lf 13892968591) (lf 100066027552796) (lf 13892968591) (lf 13892968591)) (node (lf 136902151184553) (lf 7453223270889304653832) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 1098976173398310960) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 2214830093) (lf 8855256906177794457646) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 990866691792273416) (lf 1613893) (lf 1613893)) (node (lf 62129722695761) (lf 1098976173398786098) (lf 62129722695761) (lf 62129722695761)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 9298086860234290741312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 945832894541742092) (lf 5436465169) (lf 5436465169)) (node (lf 140754200477940) (lf 9003002007648207601732) (lf 140754200477940) (lf 140754200477940)) (lf 702640708586242064))) (node (node (node (lf 22541666230281) (lf 864783491727163416) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446953) (lf 101161445752888) (lf 62126769446953) (lf 62126769446953)) (node (lf 1126020317460381850) (lf 9002893904764476096550) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326211)) (node (node (lf 87970662170764) (lf 7896161312436369653788) (lf 87970662170764) (lf 87970662170764)) (node (lf 9224227824150620029098) (lf 747672312182259720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 990895278289027120) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 990895282853224588) (lf 105565330604086) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8486466157489704943750) (lf 7231889365801174908940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 891813886658396216) (lf 7718199347) (lf 7718199347)) (lf 3178869)) (node (node (lf 31339370061863) (lf 9298113889528636407886) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605361377491) (lf 765702103854563364) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 945866979670638666) (lf 16846315707) (lf 16846315707)) (lf 7895909104260166680592)))) (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 9298140915524447191126) (lf 101716168319113) (lf 101716168319113)) (node (lf 958549) (lf 828752498369429540) (lf 958549) (lf 958549)) (lf 1153060609606975708)) (node (node (lf 11476770955) (lf 1080963973643681816) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 115455096930384) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 93463857463338) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 1237015) (lf 7822284270745919422504) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 801715507710803976) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 6979977264) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 4362346521) (lf 136353267253326) (lf 4362346521) (lf 4362346521)) (node (lf 7315480645) (lf 7453313345080875483148) (lf 7315480645) (lf 7315480645)) (node (lf 139104933028069) (lf 882808888305942588) (lf 139104933028069) (lf 139104933028069)) (lf 954870333050617872))) (node (node (node (lf 303109) (lf 9150449830861283524624) (lf 303109) (lf 303109)) (node (lf 102816082649227) (lf 1098953083654496264) (lf 102816082649227) (lf 102816082649227)) (node (lf 135254360342726) (lf 990882085223497764) (lf 135254360342726) (lf 135254360342726)) (lf 2105535)) (node (node (lf 1171471) (lf 981902372551442456) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 6789032397843495747592) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 93465736773674) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 6107389979) (lf 9298140890235679752232) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151800) (lf 882780300735184904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584210991) (lf 891810588123512882) (lf 7584210991) (lf 7584210991)) (lf 3342681)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802430476) (lf 891789699013197836) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16577880247) (lf 1098981670956924988) (lf 16577880247) (lf 16577880247)) (lf 16643981379))) (node (node (node (lf 2617434119) (lf 9298239956233342550032) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971431) (lf 91266445205542) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961290) (lf 828753596270444582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249018097)) (node (node (lf 44533509398541) (lf 116558702215196) (lf 44533509398541) (lf 44533509398541)) (node (lf 1116998273120780456) (lf 738665112927502344) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047258149) (lf 909828284765110320) (lf 7047258149) (lf 7047258149)) (lf 3473719)) (node (node (lf 85837127663781805736280076) (lf 9150449847353957941294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1098953083654602760) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991999184976) (lf 8117414170323392626744) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342697)) (node (node (lf 100616656707719) (lf 9150539929242110165056) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 76973062553612) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 909835981749305414) (lf 140754200461496) (lf 140754200461496)) (lf 864770297587499024))) (node (node (node (lf 9740061028098951421958) (lf 1116985074618007576) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11216124826914795094032) (lf 103361073111100) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725718605853) (lf 909818389563260966) (lf 68725718605853) (lf 68725718605853)) (lf 3260681)) (node (node (lf 417811) (lf 8043744272225569259548) (lf 417811) (lf 417811)) (node (lf 1548349) (lf 765686710423339016) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 909834881834975280) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 778267) (lf 138550679928886) (lf 778267) (lf 778267)) (node (lf 1622152) (lf 828739301008605196) (lf 1622152) (lf 1622152)) (node (lf 16443662515) (lf 909828286778523704) (lf 16443662515) (lf 16443662515)) (lf 3252619)) (node (node (lf 57728185999399) (lf 9298122896727891165262) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043744303020015894674) (lf 882795691481890852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298289549712696230074) (lf 1098989367538286666) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7084306408210998558736)))) (node (node (node (node (lf 1204363) (lf 119856431841296) (lf 1204363) (lf 1204363)) (node (lf 828755251310133384) (lf 9298276037806919712880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330785989) (lf 7453367401470543560740) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609204125884)) (node (node (lf 13624500363) (lf 1080969471201902616) (lf 13624500363) (lf 13624500363)) (node (lf 101717107859607) (lf 134148203995216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1802400) (lf 9002812842170206535722) (lf 1802400) (lf 1802400)) (lf 3359007)) (node (node (lf 12282159251) (lf 7822347321140702724136) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 7453313342881852227592) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 115455969345584) (lf 16040943787) (lf 16040943787)) (lf 3342673)) (node (node (lf 1319069) (lf 136353669906516) (lf 1319069) (lf 1319069)) (node (lf 7315480589) (lf 828739304498331660) (lf 7315480589) (lf 7315480589)) (node (lf 1135043461982863588) (lf 8117477222917199183932) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 927831143905607708))) (node (node (node (lf 11074084997) (lf 8043708236831480463376) (lf 11074084997) (lf 11074084997)) (node (lf 12684976269) (lf 76972189941772) (lf 12684976269) (lf 12684976269)) (node (lf 1108003719927611542) (lf 765703199339659302) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023615)) (node (node (lf 9731956875) (lf 1135039055815114776) (lf 9731956875) (lf 9731956875)) (node (lf 35737953443865) (lf 630578721601978376) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1098971775352274986) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 14698127515) (lf 102266258800686) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 909801898767892488) (lf 565315) (lf 565315)) (node (lf 16175194319) (lf 945853783786258482) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 10773348921001831055364) (lf 8043645209526441345082) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717255) (lf 909804097522712588) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 909834884116725828) (lf 2039929) (lf 2039929)) (lf 981890282822516800))) (node (node (node (lf 11208302727) (lf 10469212184) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 111057050353712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439179) (lf 846767996390572070) (lf 121510733439179) (lf 121510733439179)) (lf 17248952513)) (node (node (lf 82209907429028706310520840) (lf 138548935098396) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 33539064422427) (lf 6789149491433807593480) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564549) (lf 101162049536048) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 121506840682637) (lf 9298086850338686091310) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 738667310071709708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17181843694) (lf 7453367412465659838520) (lf 17181843694) (lf 17181843694)) (lf 3342701)) (node (node (lf 8486285992611741450374) (lf 9150548936441364922432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 6789149506826970382372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 108858899562566) (lf 8389615675) (lf 8389615675)) (lf 1080943082922508304))) (node (node (node (lf 11342520455) (lf 954858784151683096) (lf 11342520455) (lf 11342520455)) (node (lf 11289920815357025861650) (lf 990899676537126980) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12839492372788973043740) (lf 990883183661285414) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3244301)) (node (node (lf 14161207443) (lf 8855220874082240544808) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 846751500763267080) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720617126) (lf 107759387836464) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293509)) (node (node (lf 1319055) (lf 136351925076026) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 909804095509233676) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 990893079265935416) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 57727649128485) (lf 9150666037728258162766) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 945846087204601892) (lf 1744981) (lf 1744981)) (node (lf 68727329235005) (lf 120953259130960) (lf 68727329235005) (lf 68727329235005)) (lf 9150341744470226436112))))))
set_option maxRecDepth 524288 in
private def p24150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc4db4ea389fa3a8a750c51b1d993a6e0d08eb886970d2c75043fd8b020ff2747c34b1d1d39b626e8e6c9d0b067c7424e7d86963a6a731c3411cf938be0228e628917122c7174e4789d2391a12dc32304b50d561a3835487170d2c1c5438586960e121c1c34b07050aa619082a8855b0c8415642af86420aba1fac34d07e90bd618f82f485df0c7c17742ed863e0bb20f0c1b103c107760d881dc83c706c40f14289836a0a22146c1b505190fde1a683f683b706c40ed42a786420a9a155c3210555169e06385a6851706d4145428f836a0a3a11cc1b304710dbe1a4836e870f0d2c1c3438986960e221fdc34d07f50cde18e8336866b0c7419a4f0586923c12765c1af1d953a0e0da8e829ccb0c847324f1b81e2018c0ef4f19807a022212ec1db03c213dc12e4f179c520dd278ac2590196030c04446a18d4205e2789c03906a13c4676183508dab1de436a4f0f9c9e09f20e3c1db03ba004c25a81c69e1b162c785c3510dfe1dd2784c0f712213c1e34987749e0b01a427e836e9c3b032c063802486a30cfc1a84dc9891a1282487c1451c390fe61a683f8912b10346e4469d8dea1a72436c1370bc60f6422c453d8a7a14ec26642bb8576225443782b710d9225616182bd121d0aee16282bb0582225255ecf0502aa054455e4f059572054c5954e099b9e102c7044911867e00e40888ec306a10fe62c083f890ef244443b4f03827602b40b24f018ca2186277fc5b908790fe608283f8936f0d2c29284cc85e30c7c1784911936e0afc15a8910936f246c15c89b69133011c1aa4877913221dc15988a09dfb00740444efb80be07824e1c4fb09ee190213ec1ad04f9255e135895691e723cc4e182f913ad2d2e208840516953be61a683f89def13bc028850f1deb01d4779c7550cf31d0c33c4ef18172094a179c31f05e53bbe18f85eb05e53bb609e816a9dd7066c05880ee84bf0c8c12f4ee9863a067419a4ee789aa143a113c1ab011a089a772c25b1dc715242a284cc9dc306ac046822a9dbf1974252433d8cc20cf276dc9af135a1d944d94bbd977a3b6c5d7839717a93b6e5de8edb072a2eca76ec4d506a13b6e1cd8bbd97822ef41d68baa9db304b457e49759db23b6c4b782c312e93b6e15a82bd13193b664488883056e221a76bc6390c62175276ac20b03e22daa769caef161607cc5a94ed1988e07e467e439d873a0e646e64ecf863e15cc2bb82ee9d9b06ac048822a8dff1d0c37f4ecb89d2011c0e34ec989ce167a763c0f9006e103472f8ec59cb20442349c7430d253b0e38086958dce1a52760c4bf098217da75fc4b7097217da714c4fd1c513af606283c686730c7433081a506713aee33081a50675094629b831b04d602e412847658c8a177429684730c12156c3c187850ec93ae606180ee9d6f195419d4eb58c8e0caa759c1a106753ac65bd824119c93abe35e86a68d1b15b420b80f7022209f4079868c9d5b068c74e4ea78cc23a9a755c12d082e0442367c091045103ce3be86ce81db03cc0bf80ec9d53099413788069d4f069425243fd820a0ff214cc31905313a9633986f880cb0d2403280cf06dd3a8e14e8e289d4302641c246c58f161b1234cc7850d3117962f385e509993a7e0d08e9d818603c20efc1b103bd3a6e04c83869c5306c47144e999a320e5c6844e97863a196c165833c9d233a5c6e28e911b713a5e74b8399072e2f2a74bcde907622ee259dcb35168e0e5c59d4e95863a0cf2749c17501c13a461cf8397175939360678e4c9d1f02641c44e8d8692097c1e3806906dd0fa62f683e908d53a2e7458dc5075e2f2a745c3ad07662eb2744cc8307622da26e0cbc71c020ec46e04e87834203c2742c48f09413a0e2c0810505193a06061816f834203aa0b6c16d02f605ba73fc41d01ee044a0dfc4d7037d39f6279805906bd39ee0de8e7980e639de35486738efe19ca73ac5410ac5175e0d186610949174e2eb86330ba539ce10281bc9ce3199437b4e6f83fe06f2736c1a700660702735c1a7038139a637d875b8eee1d6a733c5fd0b1939962de81270555398e26484b906a9398620680f90225397e27081c09cbb16f4093843a9cb7044c72cc6ad0d231d843484e578a7e158a72ac17f02fa097c31e82ac9ca717a423545678696394a2b0c5610c6a159a729c525013e0e1a728c4ad0a1d393e367877d0edd390e28786b39c861aca726c54b078d392e191854b04bd3926191825c8c3f152c1e5461d8c3a18c430f4e4789ce374a385c6b90e071d0c38546658cca1c0a722c1af038d0016002800109e20732721c77d0e991af63be86bc9c830e6c67d47258a32145c652466b8cd61c92003c007000238fe277835c8e9f143c334c6690e9d38f628784ad0b0d1c1633487049c7717045c546b58efe1ad212cc32304b138e635a877f0d7d38de3be86b29c6b13c428746878ed21a1a719c121024a0092718c123023e009219dc31d067538be2f48e2d827e11aa715c0b904ce038a714c06903c10cb618a832c80f701ec04080248b4f18dc31a822f04b916862d384b90b41389e2aa85531b1538961d68b429c47388c6bc83b11abd388e1cf83991ad1388614e82d2837b069c0de4e1f8362130414181e29c3b18dc318823305e5386e70d85530a9e33c270dccf30aaa36ca70cc06300ce0632407c26904e6203a70bc04506a9) (q (ReplayFast.packedGroup 6 0x10d64d78f45131a193417b89b30a5a3d1c21a855a9e8f26bc1ec88230f1a14d44cb80c51dd50f664d7878d1e8e1e34188878d033e26bc17b89b30c8a14b47a2898d03320f627a3c273061a26327a2c30d0f1938fe2f58e3e9d2719347494e3f877a0dec1be89ad090638fa7a1c1751e653d0635887008f1b15843c64ea98462149a3c6cea90f1a3cfe3298eb48103020405780ec9e7b030c15889751e7a074404081c304313cf6158897503a2096412f822f0c7a3cee71882ac9d5326bc46e878d061625fc099830f131a064c17b882304e621b4378869b0ca612742388ea89e7319ec3af4f37815e02ac0124f1f9c620a9a754c0a702ad269e29a8f1e8f1b3aa432e88dd1366269c17b8ea7131a191c0c985011046029c3c68f3584ce02e4799c32d1e4e0382798c53d0ac93b6e2f78141050e0bd2754c9a71366237417b89af0c8a14b475486350cc226341898ee5129208b476d8e491046033c13989970a6a3a4a772c53704d23a4a76dc0c31d8f08b47244ea9935e26cc29689a71d4e263475a882304e63462749c86d1de2156a71fc14708d91e26304869d8d3a1e224d3c1170eda1ede2b089ae8f67021c076476d87a60f344118997010e1cae0d180c501e1189609b845a8c17098413689491046176e0618eea86cb0d94266450580be077a194ce9302ad045e08b865d0a0a3a9c485898d1e460ca2282c1170cba3cb428245d9931a3cc4485450592163a9c4c683131d52045c17b85d889231244251432991ba064c17b8eb510463b1c053889106523b9403786f10d121a6c28245d9931a26cc32388dd03260cb4378869b0d1211f448588910a02208c053806f0a0b38fc06e45018cba3ad222bc13f08d90d5e09a8477060f177422d4117860e18dc31a8643135e242c17b86530cc226cc4c6852d04de045c0cf8357104606641e983d9865a1bac37787490e96156c313860908e2127a1abc90b135e0c1c32186350c6e194c330811705ee0f641ab44358eda1bcc797819711210d5e0cf89af12162634137849f135e26cc29684851db614d44cb80c5078e0f241bd836306ae269a1ecc90b135e0c1c32186350c6e194c3308117033e26cc29682f7079a265c06283c707920dec1b189a7093e0d5e2388485091e26b44cf85dd07b2182422b86e70f0d045e4c6826f136614b417b87b70f662374189847d10da1bb437586ef0e561d243a5860b0c12189431385db0bba17642ad8559135a0f4c1e685010a0a051c41189970d4a068c06283c90ede06341ab83630b16045c4d3840308693cc644882d9057e3362795c1470bea11b2794c36307893c361b183c91dbb18f421e486d83263cba183c9af12163ca479583071e462372183c2f71d6a208c0c880a707a621b434286870d321bbc797898d060e06944bf8edd1e193cbe326832c90db21b40724f2b9e563cb60cf84a49e5726bc4d9852d0c8a3ca448582f711ba11f4448818f1d6a208c05383d300de039434286890e921dac30486270ab53ca648582711d6a208a793c6890de13c960618e489e4712447554f21807e391278fc0bb07793c763a5855c9e1b04cc0ab4efb87462dea778c6f30ed93b96238849c9dbb372423d899e9d8f09b47634ecd83461282763c30f13190ca615f826d06513ad60d184a49d57067c2504ea984de09b413089af10462524061822d0a823922746c54b1c913a2e33586fc9cff07e46014e6f99c20eac5bb4e5f80b601740c6462f82f218ba72ac0e10ab61a2c3b64e3f82ea055a71ec01b011138ae26f8f0c867b0c7419e4dc186c610f243bc1050b020a3a436c06f11211e3673a89488f170c8c746478589a638f212ec1b104b91a361918ee4835b06b4346478380563aaa3bfce8b1b811df624a886c873b0e7c1ce4779805e3b723bbc31b1de10aee15d88768ee709c47544769862a3ad23b3c1a71d8d1b3e28d86ce8ec3060472a4745868238fa3a1c0371cbd06fe0d381be8e7b00e473f46f589ae39ba13dc1ad04f506e60d381b8865f0c54197422b835608aa114c1ab04510d7e0cc8e2a86b30d041ac431986820d7a14dc3190535073e0d481ce839706a40e541cd83520732129c31b04a506ee0d381ba84ff06b413f432b862a0caa194c31506510f7e1a283de86b70d041ad435d86820d721b0c34106c10f6e1a283da87bb0d141ee445b892a116a1dec4990779115e24a84568de71bd4379468b8dea1a2a0bcc74502f11a6e3a2869a8e2b1d1438a46e78e8a1cf2344c7450d11004637380108d631b9c358467b8dce19ea336c7430cd91d063a187408e6b1d0c39a47278e861c9a3a5c7690ecd1b1e3b486c68d771da435d472b8ef21caa3a4c7850f051cee3c2873a8e1f1e14387466f8f1619ba39cc78b0e711c463c587108dbf1e2c36f46d18f161b423a3c7610ee51cce3b087328dcb1d8437246db8ec21b6a39fc7770e7d1c763bb871c8d9b1ddc366467f8eee19fa397c77f0e5d1c6e3bf871a8d971dfc36546a58efa1a92331c77d0cc51c863be87208c5f1e3431744b38e9212ca352c74709651a8e3a584b282f31a940bc469f8d4605e2337c69f02f1004633780108cdb19b400846678cce0042331c663002107060d384d903810b9618b82e488bb125422e4459892a116221ac49708690f861a283e0867b069419e4eb983623bea70bc3471c2d22661a38898936f) (ReplayFast.packedGroup 6 0x3fb624789849fd715dc145498185f22602770c5191dc13fa61e3836e9fcf00ec0df86af0dfe3f9620a835091a3234c46882fb11bd3f8e2e081169fc3044472c81be9fbf13bc02883189fbb00dc0888e5903793f6e2e281169fb315bc07d83de9faf1d1c3564fd589ca3f4e02083549fa315b42c54fcf9f9e0acc15c88869f9f21ac15a89049f9b00fc7e5c4e71c893f2619083231f8f017c0ed4f7b8a6e3dea7e2c6d10dd13cce326819904e63cca7e1c1b30362096a21fc3f3087d3f0632b855e8af715fc2bd46098bbe182246ec0251c3a23727dfc03703713ef6053819102ad3eee724825f046207542664fb98c6610f27dbc18308dd14e605e85389f6b18cc7d9c63d0abd3ec603a8faf9cee06f27d6c1470bea11aa060c0bf018200927d5c48f1f5319647554fa79e4e0cba2d5c30b1ddd0a6e186833a823b16ac08e829a9f3b0b3c7ce4fa588fa1e22351c6b10d453e8e6938b5303fa30e27d0c20118053e7e27183509f3b196c74a478985fa1e227cdcf9b041207ec61c4f9b980a080c6934afd95fa3e6c60b81fd19bd3e6e105820517e52bf657e8b2303fe2b227bcc2fd1ef116a6719843c82330af408c85a905353e667cc8d8b0b8a38527ccc5c10b8e36327c5c13305fa177c7c54dbb977a0e746dd83b11be53e5e08180ff03193e560cf848f093d3e4e18f813d03193e4609e82f29f1f152c06783c88533047414c4f8d86e2088a7c5c6df05c93e262f186249f0f15dc2d142518332094432686c50dd20cba194c1910c8a029c71f41d983221a2434d83288197032c0ec825e9ecf3d9c0704f8587c610ea7b7cf6f02860a227c1c04f039d26ce2a589b29edf3a0c7b7828a9f0319842504f7f861a3aea7bec5dd0c113dee135855a9ef314b43c44f6f8afe11aa7b6c11f054d3bae093843c9d1b387412f49b3819e097a14cc5ab053126be0a1818c935b18c431a846d030a0f1a4cbc2c91d2a18cc31a88908d3b1a740ab498d8d361b823c4c1330bbe1e240ab490b8d3a181a46ec22f1c91208e0e8825b04b218f4411489183a2097c411c18905591ede1f18e5c8f6b0c147b6476d819e3a321dbc6690df1045e3db8117076e3dbc4c6826f0eda242a08bc7b51046224408b819b1dbd22463da8823076e26bc1e68997018a3bac08b47b5876e0f4c4d787b5022d182e72f8088822f045c46e8f6f131a3de444881a30946194c4d982ff0c15267e0c280f09123224479f8f7891231edc46e8f6f131a064c4d9864705fe11c429684910bba26b4240899f021222427bcc823076e0f4c1e789af132e1a1632e8e568c1711f467745d98d32055a1dbc3b70d0a02c42ec86851ede2634305890b0f660eda7a8c13f090a05aa4a4c0bf01dd17661db8685016203b47b785d88d0b1edc1db81171ea21a1475b898d04de09a448589491eef021c75646859ea20edc08b8eb71eee068c32984a309061a1406280f10bb3021c2ec4e999d3233e27bbc3b701da3d4408b8eb70bb2021c1db4f75896e13142d14f5191ba26cc08b8f5113660edc7ba8501135d3c8e1198f229eeb045c2968da69ea30bfc7a84f739c620b527b1c36306e52b9e5a28ad103da2b9a7a9c4b71d1d3d161968f4182ae3b3e34d86f092ff02ec07045339e820d421dbcf6f131a208c2998f73131a045c6758f75033e1ee44d982fb12fe0edc4a48f631e8a12140678685935a265c1a58ece876f1ee44d98647033e028c08b8ceb1ea63d24342870f1c7e26bc32e84a308e2123c4cf85a11a3617f420e83b69eeb26343dc819f022e33ac4d982fb12fe3bb424785a11a3617f468c45339ede263441185331ee709cc13389af12923dc632e8e749ed305fc252453391ba3dbc4c6811719d60bfc17c89b312fe14cc4a4822d1dde06140a381451c9226b42a2854b0716265c767c37d1a1114ce41188dd1ede263408b8ceb05fe26cc7b480a30ca63b3c4d785630a7e14cc4cb4f6f822e3aea7b6cf47045a0cec0bd817f1e793dae0bf833a9ed323740538b809e470a0401247b98ca63c8a09dc1330f7104e609c813b00491ee617e87b89d6f068475b4f678d0e1a7a7b2c13902d1186e32985eb0c353d8e09e81689ec316d43204f5f86fa14e629c83bc8af715ec3204f5d8cbe0cea7adc4d71eb306e42878f578cd21aa27aac63504bd3d1609e8f449ea7045c0cc8f519d7626327a7c7630d8a094411282489e9b17cc1794e3f8a5a38fa7a5c5e90906186a71fc0b90a6e3952299c8230176045c75d898d11ba029c0c880e10d061a1434387110d321bbc299897f05f23d2c1968621077a0e6c67945338322045c75d898d0176029c07086870dde3cd44d986830e2238fc2998539129208b476381851ddd3d2e09982f902ad3cd617f864706593b3e08b8ebb131a09cc32681910a6e3cd47a482f905fe1a0c343868912fe26cc36286ef0ed617ac32982510eee0cbc2ae861b0c3208940fb848d1d9e091448581c50b453d2605c826701c13d1e11686310c6a0bcc0c28ec69e8b08b479ecec70c760bca3dcc5df05c91e363238490822f045c3c687b58cba3cb2248c32d086b18241ecc7490dd5045e08b89af0eda1e340cf89af022e0bdc3dc87b507b2208c21a8f45131a1934134894906220c2405889b312fe14b42ef88911e7a065c3b486eb0e9218242388473135a04fc0b344358f1a067c21a86530921))) (q (ReplayFast.packedGroup 6 0x2e5a6c4c6010bfa36221b0c4f306c144f60a3814107f544ee07c8e0aa26b44d40de5139805a43d40288e78a26f049c1565059a0b21a9a7fbcff70d5544d688386a6a10313cc840513382fa1292809c6cb202542be8579098a263064c897c2ff0ed144b639d86eaa25704b459751299e0a019412c5127841207bc5f25125822e1f5415e8812a247045c4b982bd111d389e7138d830aa23602033c06703c1448643b82ae926321d449c84451261447e03481dea23b2b0c0f98ad4853f019c14f510b818e442a359c4f121321acc2864fc58c96065c7e2511b8aa2371288cc6350c7a175288bc05f00ba0aba88ac5a109d5444e71c81cc8e071ae43818e62853f0a7c0f0510fa226154c8875113987215546175111873e0ef2887c551185944362228e629f8b04647e2832aa217025c12c510989e21432883c6bd0d9d03ae0c480eaa20b18d431e85ce9da7082c7694c8f991e07c45aa510381860962880c98b022e43fe161888e96bb0e8c1d58b5ca1fb30841d88b5ea1f705ec0c280eaa1f319a42e08512a1a303dc868478b80ca1e2a833c03320cd23767e188dc9f773b8c7dd50f78a3a0e22264c5b50991413e269904ea14b07cc85250b9806641d2850c4072171413626c90a09f5f07f47d74fe1806e3f82194c3d306513b963268ee49e2713547894f5f89a24132128c27304a102f605e8f5e9e9306647a441c7835e071a87ac02d1ce53e0e0fc8f829ea314fc1e4443f8b6a10fa79ac1931e6937260cf8f508ef3194c6e4433f867e1de2367c1ab0d9d43ce65a824f190143c60bd818501dd31ce27784f118e539862068e60a1df2bf40fd820915a943b604690eb8a3208a2874c4df06a1439e22f83888993132c2648e33004a0da421e4eeb8b7a3baa14dc19d053543961169084a1c7025c0498e48a1c3067c24f4167830605f40b34fa1840e08347d050df81ee396a86ec4f10399436e062818ca1b3064c0cc81970f9d367e86c83ad072e367a86ccd930736363a86bc8d3130a04244434eb7861e3ada86ac5430999434e31d83c69f0306947c0501f8c9e173a1fbd01f07ed398601b8e60a1a315b413e50cf88663f62866c5770b3d396e01b8e5b0379432e27382111c893c3e00083509d5f03dc2b68f0f201d1d0e0d387431d5e1b3a2d5c22d0b55432638186aea18f139470b502d9cb242ca803c20509ae401c005902ca18b00ec26b841506a21bd638086b10de9410e07c84052085430e206858aa183135c0ff90bfa0e6411285ec2131f9942ee7658374a17305542ff8e60a16f084476550b58ce61a3a859c037022142c610a8eb8a15f38dc33850ad8356093c3674fb1809e3ec2822c4d703fe4112855c74d0a1142a62e084331413100c504507d8ede41f2853c6651cc51a960d584d10d494296278824f0526072a851c1e51d9514a62948508a14317ec2c3509f849e1ada84ec0330de922662748898a1370eec1ae509989e2013c0fc81cc9ce7135c73950978c2a169284ac2dd1d41424e10b8f20a123199439083df07ba12b41be835886bb0164279835c9cc315ac7838e60a11f27b422289e6a03f12e480f508d81f204321c5c09f0a4a0e2a302c577051d0f661ec8604a117034c3e74f079e0e1632761cec30219422622590878e5e1be278ec32f1e3a1bba7d7c02901a63d167d7807887fb0d341fe4f4388fa0f4c05381910c8a0bfc1398f431e8942162fa814705e5124632385dd0921420e1db850ca0a7171c0fb850e9c3f0a7470f828c9ff7134c7fd47278d261c9c8298110a10301640e646818d221a027d9cfb30b9d41fe2e08448a0ab069c206856b01f21d9c3a186a70d5a1c843a39054a0fb161c83dc52d0a1141e60d38742a0ef14941c4507589a24134839cf57037941c61058c06a0df0a740f04f8389e23e0a836c4ef0a1d41ae35a8666a0d30a7414650679d8a39b2832c233028a0bb235bc1cd04ee1b3435b506389c600ec0de506183ce06f27cfc03b1f3d417e33786e8a0bb064c7a240fb81f615bc1f0505b801a09fa800c4150ef7138c01d90008de71bcc3bd46e384fe03cc37150599c6e073282bc017003e02d2733c40d0ad6399a82ac58b20a711141ef5051849e09d272ac52d1ca9413e2e1858aa09b13bc2a7850ca09713bc822504980e63bcc28650478b8e143a822c5550a19410e0978110a08313bc286487d84d609cc43e503f9cee3efa81ec5751df140ee0989030a073034405a4ea5805e0d4475280728a6700ec29950378cf601d281ac679206140ce139826b12a13f3e22f83f492033f3c4804f09883a3c22818c05100e940be2e18116a05b00dc09582011f6140ae262859e8a6714cc0de428985160a24260801d03c540a604b8238a04f058c1225021a04206ea812c525013e08e2811c5510a1940867ab850c8d4b14643524f5989ae080c7ac501f802e0d5280ec0f7201e406e7838782a01f134c80750198cd61c2280bc7570d6206ea80ac4d30b823bda809c6a90379404609680749fc303dc7f0500f8ada3fea331c663025a19c403a500d86420c8c805c4fd00d2078a804c63703021292803c03702563f82802c01b0169400e0988074a00314cc7354fff89de0d627fec45f1d1d3fee2e084170b153fe627284251c2d3fde3ad85309feb278415e89b49fe70444783858a9fe3262c13389469fdf25cc4c582b5111d) (q (ReplayFast.packedGroup 6 0xc087445b879a1fe48ee8922877b0df429a86450a5a11cc2ee85570ed61b9c38a845b02eb05d41de516184ae45828f0c41d0ef5477e0158fe49cc313847304e6789b2399a194c26b0651473627191cca36f06548db51738b6a45ca8a3c5e9228d477632c8eb4a26f16f489b511f89fa447a21fc121087d1c9e07c87269c7f0f4c71f41e9989a07a460151db83da310a8ecc3ab07222e5a8ebc121135d3a467488bc197820e8c1d5839117552e4e8eb91d907460eac5c951d997320ec46b051d79b0635a41d28b9ea3ab0e446af51d38b8a171c6944e7f882a39fa8e8c51d07052f065e08393074a36fa5e0cbb3071a2f028e3c5c11e15458602f91c6a2b7060c2354f0b89be00e420e8f0b0b1d447620d84191a012c8e130826f12c513de27b81dc8ab315644ab4add96462b72797c41f113125364a689569de33e8c73bcb0b040a30122accef10ab12f96797894d9de22532591d15b22c2447256fc8fd122e09a44944ad5805a01c473b8e6a9593135c70a4ac397ca2b7c56a8ac303ee2b2256fcadf040607a45764adf95be2c8a5f2d1d1041a07d41008be4a3a347445ef81f9182d474610281eb18b1473e59d838d07462cfa8e6c4db09aa30e28e5c4d709ba138c6e851c9871a31ea8e3c4f703bd47166178397184d46e61cb8bfa95bf07b456f51b589e246ce0f68f5a9fe307ac7f84e7f882e340256ece7f16122b745624e7fa36639fc5ee51b3840a07ac62651a99612080c5624add840a07b456e519b8ad616328bdc91505f2231a573cae722f607e41028be2a2f730b40f58c809fe3013c73d4dbb8072107471545818b023fc25dec4dd037925ce1c883a319ed25ae5cf83931af1256615b82c3112d255e326832e929b19342ad45598c9a156249ec64d0ab23bc479748cb845e02ac1234833820a10b2415c22d027a0c2417944598bba04d423b84588d6f13cc35b46df92ce1b7c41c482792d609cc4ac439d977a36ec1ce83b3075e36fa3f5c26711951a5e2b086968fd301640e74781a04a091a34bc781233618d434b829b0fa6203c3f484471d0a46d23f4c6350536203c8bd89568f03466c31a91b90d2f1a5c8d982c906791b7e3f487eb05fa20aa34bd19b129a0bdc8d98305061e1e0408b91a90d2e25cc135893c8d2f20cc46d894712fa26c409986df0d2e209a419c26b119609ac32481951f0211c405388328f031f544098821022e3e0441287e708e2192440188150dbe1e04304c52d0c111b7e36886df0232093c09d494d9d76254c4a651c382fa12824a6d19b1d7624fa402c94d10094706222898688af121422b51bf9aa2356c1cb8d52a37b00f405a47e985f60bfc3f451bb8aaa154c70a51b985361f4c40784471d0a46b28d9c953236540ce81991b5a36a27528dbc197031e1faa4b5c95904ce25aa8dac26712c5255e139826b12ad46b68d68830a367466c49f51b1812a0bca8d7cd810b8236128d6c84704d220228d5c30f1d75253e1cb8de69103220441c494d929a09cc4a751a990f609ac44751a7888a202a7f8c10507f526d608b881705861f524a6c94d13693de6767864a92b3278c1358958904f11f47de436180b20d82402c827100a20a24a6c26b1299259e41282ff0fcd128e0bd84a292af111c4a847938f3209a43c9494f84ce253a402c269100924fe49f880292a73fc4139826b128124fe4108269102d2206408826910ad21f612787429067232c49f8f791295202e43e8833101521f643e826b04ce277243ec95304e6259a419c83304d2213a407c87d101e27841338968901f203c4ab487da34e21523e9c88110fa1f5c13487d29103227c3ef82671101469e4078836a2cf18f48b390d4a34b21dc21451a38032008405a5005802640128d0d057051d1ade02c86b6a33f03f48a0519d834603140774f8b9f161ba28aec60522b9192e325832aa33718d475a519989ea0dba8cbcda70aa236928cad1950aaa15445a35195968a154c5a9477d930e25e44c4877d1309464e2bb828ca30b46144c5466781f2199a73dc02d1cf53fd644b82b7113d26ee4dd8ff4a32346148c6518f820a10ea075c17d01d5153625a854ca31b278c47282fd138116a68b685a8a2ef05f48bb518b836606bc123518989ba3d128c3c24905e208e22a6c4b70a99461646d82f912f9460e17a8312a30314741c34ec98aee3b228bfc095012606324cfc17b133d109e214842f0aea167a1a6c34d068e109a8bac17d22e945f6062808701e10af615e893ca2f718d474240bd817a1c54378517982fa10ea8bbc18901e145d60c480eea2e70f9421d517186c610da8b7c1b1036a0aa273cc02d1cf243d28b3c36322cd43562a390d49e833d04195516d869a0d2421b4edd82fa3b724cbc2c9132e1d860e88760a2d706cc0d89102a2d318542d0516787ca10da877d0ef040e2bf28b2c2fb0bbe1614303514d887a453421b51638b0a222a8b0c1ff03ce2bb28afd15f185a079c6404f1b8a0a3c6a8afc1ff03e62f8a8aec8770859456e10581f103fa2f928acc127055d455e46d8109133945560e8821aa2a70b2c2e851519792170c5e6514f82f611aa4ddc2c3056a26ea8a6c12107f5452e61181fd166d45268a4820b03fe2b42333c6730ccd452661681fd1689451e241846ca28b13bc7ad4f45805a3d128a1c24d03c54506080818ca27f388c5cf8b93072e) (ReplayFast.packedGroup 6 0x27a2497c495092e27c203cc495092e01e44978a1714a61ee44f8ca0511ee042445b492f9d4e125c24a807913b61c641c7862d02e6264c32c865d142a284c2c28a051f2a23dc17f892f08e217ec24f893d034609cc426492f892e01e424a838f1326196450a8585140a19745098ea713b6126c24f81a3109a09cc532449b892e12547ca88f705fe1974509849913e218a40b9849b07a614b4426878d04de45f449749939d4e125c24a89db093a3ad47968471109a23dc17f89930d321bac79a82730ac2284a4c9c1771f7901e61c78499092a01e41b1899294a7194c8f94079949e01e424f841f06e501e67ca8ea7093212540bb817302fa05fc0d1843d00f218cc31e849d23e60f2423889fd139227ec45488eb107e0bfc1618f791f79293e24c8495149e05f40bf843d00f218f41e489e993d227ec22388a8949f043c25286330c6a194c21e91ef1473126424a8a3913d127de24c849713ed128e32984a2949721141e98a069473126424a8a388947120c25191468bdb17b42f884cc949303141e449f793ce27d42c289f68813137c2044a4190a6161442845638ca2158a51cc9fb0b0a27f2510c045013202d238cc38f082e0e3c2e087190a9e134c52087330e5e1d4c3b8858b8a1212b42c547518086391238fcfff242a290238dc5c113d91c6638d8aa90e320e3c24b85c1081e112439686651ffe2a2438f837114691c7e1c784970e362aa420785c108921c6439b86b10cf604b487a8a5321462a5403b471b8e320f541c784970b82105c224872d0e6e199439086b11ffe1c7c544835511320dc40138a531ce628d238cca83071e134c01c8aa4801b003405444eb8ca612721eac5610e360e3c2e084eb14d2153c51c84b507aa01141bb8719220a4774087865902fe067c2e780b5200a16c404c8fe88e33126424b89ff23da286225dc65923e10f561c784cf096e13ac274871b147229a41ea85c10a9e12f425d83a70722297c5328e7d1d1e02640228497090a02d4062807d01d2477479b8a2123ae28621eac54f07aa07fc2e08513146e1d5a1eac54f008a12642e08751144a1c641ea83a7072203445278a4b01323a3c24280b48e331c643328fff06e229223a8c49901b2082c1ea87510a2529a627484cf14a629a42aa81ff0b823a2c28987330ea5290624b907e947b15545344a3989d228f452983ab147128f62678a411486153c51e8a23005a08148438bbc947b0dc451e84ef1ffe170433290aa948343e41d58a688e3f0ffc20f83db15451c6e38d8a4107562ab238dc4eb09d2294455684b7071e1c7c38d4a6b890a438238fc14b074e0e445538a911ffa058c5508a770bfa398238dc4eb008a13a45288aad071e126453385530e3602d406883d50e3e28de35890788e3702641c88a9089d72a14540838f150a2ac454183ab147612dc1c88a791ffa29f404c8a370e421dbc53587230e3612642a784eb07aa010c81c50f98932155484e80d7240d421e87c86a89d17125c2e0841708912ac65428a7f155f0e9c5414a85950a0e84555c3a315512a9624b84130b822a941a84a85874a0e3c2678a8500721022542c471096e0e8c1c68a84954b421c2244a9581b229a2545c06106e5102620483511d160f6a542caa914862a4c7fe8aa287b7125424b856b07b529ce07490da94d7058c7338a72946f15ac24a8497146d291604c8024946f100c1ed4707812e00921c7c38f240a2a121c7c707146e0e3c552871d892e04b4202844b241a1c84396438f871e12dc55883ab074e0e445228aab1ffa2a521c7c707146e2abc24b8a6b24122914022835507fe107c555812d071e112c54a873101321c7490d4707955e010490c835506e2485c5458aa51ffe107c3838aab0e3a0ea41c78a45152a0264535921b89320f5406890e10169486655784b715620eac1d38391148a2aac54a8ffd154a485e1b88a8b080a3ffc80c920ca42b1ccc3845213812602641e34fff8932125c7ff52118e66112a907c2030375483624a849701f20f72535c55514d5482e028835aa4130eac55847518e3a1d42903c3d50e3a1aaa902c3a31561480e2e385128cab195419b506189c64182014c02900e548062fe84d90a6141de19085b30c81263604f9076827704cc09d898d1f7947fe23e847311ed15e62be85790c8147f60638e48a3f742740ff86ab0d9a09d2809d01304e947e62b985710c8147de27385a48be73a3c2f9852505e516b62d785ad0999156e29a83d10ab5038e0cc80e2824f16f409351f58346198474a51f3891a12728f8c5b10b9d37061b18dc123df06241e4406f833201bc13680e39f4e038a4abc27312ad47b61b18376a3d7193c30b51db86c63e3a783c42306a901e62d8843c80ef01e400080768e7b137c39e856d1e0d46b632c849c8fe71fcc47f87fd04ce24620fbd033235907a68ed81e9040607dc5ee493f89f2190247dc2171d951fde4a9893e8fe71fdc13982690fe51fde47d826b0fed47a632c84a092373f0c0128e1d00be097a3ffc91b0ffe09cc49c4c5983ce07ec62c51e783322f928f2c199065939667d380e0821700dc0de8e590215478e2ba83f4a23b447467d841d1a49476e66f91db17e54486290838296072c1c1cd8b02824f049c7758e5d223e4482814d0290489248e31886390b9d155e70d8cea822b18ec318855e821f19642524003822a)))) (q (q (ReplayFast.packedGroup 6 0x2c40b5401980f20d341b2801902ef1e54272849f093a05ec32c846b02e715d4211859c80330d9453580190932125c24086f300f20d34272836509020d5400a801902e6129433086330c6213142ba8387132505ce1a6807909ca0d94240835500823fe42388a6b0f2a3a9c00c85830c5212640bb81730c46068c2a188630fb2226c1c788ac86cb0d3403c84e506da109424a849900320d540208ff90a8622a21a6c34d00320d941a583d4871f0bfc053845a86db126400c84951d4e272403c85830c5205cc311849f21c212740d188a911d6196432e8653107e27ec4fc89fd04e60b0c17f838f065d0d361a684b700321a741b6438f871e0f621a6ca6b003201e424c8497069a15cc2ba846f11d21c6424085c88e331c644f3446f80f215c42ba8573098a006421d818308de1a7673e83d4869b1e5434e848106991e56329848309391a7624b849900f2006434e859d0cb2127422f83648e330424453469d8cc2067c0bd869d08d612042ce89e90de7279c453810911d111ae235863109391a762418e528cc3129424f810f0c2212042ce44bd86f200f45e043d5897a0f54541462d807a2912303c4c50b4912f61d584bc8a87150c1d5892e8a8704b451a43598cca0d6225ec3a31475116e34e8606803312f400c863100f2116c240849f02f611ac211834c88b70064329865908b512f600c8661097a1bcc3e485428c57068419a44bd8de6125c00c865d092a18b4509866113b612f41c7c0790b0618ac0b986230a9e154c1c746f3803218b424a84970cb22852316c7c9003117d60d1849e8b9311ac0bd849e89373efc01b80f71d89006624e85c900321204529849a8033172400c84971cae281c1e98eb510891726252817d02fe3c322a1c495092e276c16188b6897b28f4556445b8b4201e20a3c1470bea0bc200cc019092a125c753849d1e5a3ad44d18471003201e42c1862902ee188c24b848308b612f4432889d0fba0bfc4858fbc897b006424b810911b1116e24b885307a6395c50d40199ed200621f7c3731fa60dda1eac3a514850e3e19786f30b910dfe25e84cb0b390d361a68aab14fd0d361d08aae803301e400c834d06fe15d41b1884c86ff18f41ff83632299006600c834d86c60f2200cc079003213941b683bf06e5006603c834d0aea18f48b685430a8e0064266436d80f213941b2c9ad15260e34541434d8c7a213421d83bf13e100661ff801906aa3d8a03cc38f082e0d9422d84a5030205fc0be8079093a120475a834d07aa18b43cb879506da0dfc31e90d507de10ea1bfc5ed0c820f1c2da837f099918b61b2845b094a05fc03c849d0902120c2388f2d069a3a9c1e987ef107618b438c8a0e90771c644ea47ef91e21c661b18f508c5b05dc31182ff014e417472b91db20650d9603c845b093a120475a849906ca20ec1e9856113d5116e1a68079071e1264319865d0fde22bc22d849f0346105c4f5855987a620ea22dc079069a18cc45787ef0ca6197432c8ea70e3218b424c8173090a116c4e389ef13da27ac473852d10860f4c17f891f107624f47bb826912b5116e3f786530cba19641c7849912ba116c296899888b712641c786590ca61fbc03c865d12ba1214753871908b6273c50188430ab22492421c62d02e60b0450b445b89320e3c32c86530fde01e432e895d07a6210c2428ea70e3218b40b9858511de27344768f7705fe116c137893c92bb28042c289fe8ab31fbc32986591d4e1c641c7862d093205cc1e988431eee23bc4e78a0312be25741348558935b0e441d18a7892bb0b0c45648ef8c5a12640b985850a5a27344ae88ed04d20bfc49e48439086161442048af89023e140be849e8fdf0d343e4c6350c6637021b6c4c109860db4502434d80f20e3c24c8497069a1f2431a86590cba194c4fa8a1d14320f4c296885103463af424f845f0902282455147c980f20e3c24c8497093a3ad424184810f9227dc41e83d31f6627ca3e4c079093a120475a849706ca21141e98e57140d0d9620b838e869b0e3c20b80790932125c1a689e70902127424f865d034627cc1e9883c869b28e403c83d5115e1204529834d093a438424f89ad0cba05ec0bf81a306fe0fa41e484970fde0f4c3e483648fdf125c429884f0fde14b423e8aa8915f01e438c8497115e19743298a07141614b455648af892e3a9c4e8817702e6188c24e8eb51e5a11c4241884511de282c05388af05fe0b0c7a04a398b7e01e41c784970c6a127475a8483090227dc29f8a4b0b7e161452083d31435288e31a83c2942f09bc2ac4a05a1aa0f0c1e4837f03123bfc26649f183060624869846e93273edc21d492f825a288a426c439086e062431e83c880f3125424b892f00f2285c4268a150cb2264a426c497092a24bc03c8a17071e1614502849b892e125450b89930cba284c75389db07a621347ca81a323fe126c24f49e9821e16c48bc4079925e3a9c03c838f0c52126424a81730c4627a421d843702fa127c08784a508e219744f8848f1472272447588a913f627f44fc82c305fe14b421ac435065528e64f4807922e127c61b18a3893d301e431984a502fa10e424e84711e5a3ad42d8892f1d4e0d8c24c849502ee05cc31189c911d620fc45489fb13fa0b0c17f8fbd1d9e0caa497c079071e294c3dc8653094a05f44978a4f087616c41b18499092a) (q (ReplayFast.packedGroup 6 0x370c6e885530bc6007c4ce88650da70e446de45e386e204dc0f9803f035e01841a480251ba2370c2a985610c462ec411e910b195211761278946826f0dc40f28f21138e139c4e4803f035e1584030834918ca31ac6368137004a0e441d58c6301322d9a09bc2090aa604dc216899c84ff0eac5b3413781ea0f5c0828c53201e3abc2b6876f133a03cc1f383eb04fe0e444d289ab023a04dc2f1845d0e761b4a4e4c1e51e42105420b89c789ce391c0f98c6e935b105c6e949a38692096c3b682590d9618f48cc83671c39264e591895104ca2752404c80904c60984418480992a209b4404495588be10b23b9c77317c207cc611477383fe079c63546cb898a1b2a1f9c77307e6098c130883487e72034136895486cf0d241b3812108760fcc266495f9b020e945ce495d92922f7c0f98c16929307fc62c493d982e170460d492f8496025c1224727880a1c9a16ec2dd20b608aa3dbc1fb0acb138c299453fa23e38a43b68e651e09083e10785611315083e29f8f2109ce083c01f80610ac91eb67418cc68acb15943c4d1dd0111159648281170a0e34a42e282d919bd14fe3db898514a6263c7ca88d3010e205c4438195042600fc03087ad0f56071429f898b0c8a1eb43d5847d014e0ca42968789128225e4116868d04b23b6c70e453f9dbe19740be8f310aca45cc29f9198841f083c48247b7842e221c2238443022e261c36bc6590b62175235dc64f0c3218e480f420f8ac2262c1388265102e083c4a043bd8b6210ea107cf711316021c48283bd0a0e083a1dec11901860ef47258982877b3dc44c583cd23ba221c0438905022e0b641628d808233221c04389051ee2262c08c91dd022e141c2238445130a261c52987b723b6263c4c48983079a0ef208cc1c9010e3dc44b782d10232083e8ee81168233221c0438905057201ac4c5850702321b5c35d8e27041d24ae1e98f7a924b3c4400148f18b7a4562386c45f0b011b2e118868c8ae713c4829452989a21544901450b809e142a290c5731e0900462028010814b02941d883ab1a65142e0fa90028843108448e44b38d7e1b2c13b41cb83e6154427884d1116e093c35f86b50cd21b2c0e5850b056e4142258c52108ca0e221a0c98d0eda0e1218cd2110e11003e21984ef06821704201856b0e1a003c00583190e12199438287470e9a12cc2948586814b0eac0528d4288d7093c23540a589a20ecc1d588f1014a12c41ff80311a8234dc21283711a8a2c442e0812d10c512c669f841f1a81029647883ff0756029420f84b11a8634fc07c870d8ad613bc26c84330b820f7c39187210cd241f2258c8f1014a10941d58d44814b0eac1d98d40802304b407c8345006201442198925096212b418c870d0d2a19ec008810d014a01c2492c12d01f200c4028843307be24f439448f1873e0ecc44c88f11256005c07a801f06aa12dc2728925025a24bc4a4841720cd252669e90e71a9524be60690e71811249644c88f10756302c69f8d43025a1014492492b925e24aa49ec6950cf604340538070925f24bc1d5839f0766101449e8d41121634ea49ec3ab1a7d24ce81a86ae925f0eac1cf83b3098a12e41aa8015125610146a08d3b21ce34fa495c3ab1a8623c409688990756302c492c4d1006243d410286af1e8a1a4c33c80a700ea002c08648f187560e7c1d988f1162222641d583b300820dc46a08c0b1a8634dc42984dd09de351473685c10d5a1aa43a3866920f6163a478c8f10082350442984171a8923c658a8b0f11e2214c00b8405162624762ba890b88be0fea478c417163123be6d8841d1b2523b679380de91d30be443648e7856a09a44a648d982660bf40ab4607896e181a45dc273103520e61029138900320e44008273123920e61378271107122de12790ec82cb05a47fc81649167109444c48af849e4262454c1a301dd229e3228e54913709cc1e88be490cb10bc873842c90c715ac07c8ff290a710940b8c4e506a903964dd88bc81bf037c0b880e49087191c09a847720b920fe2db82d9055920ee1cb8e408cbf197c19b47ef861e19523cbc4c51cf9182632286088e33135475246f38cb60a6a34ec4b509821692330c2cb0b661752230c46107e918a61d483a71765188e31183a50762380a311cdd10756370a2cec3a308d114160588a6b21c2123c0cf84a50c66020c28286230b3a3a42311c35506e212e48a6450594d614140cf80b10b391416282837101623a42282c0870106067c252863521c2123c753850114d6043c52485db0162188c1c18e9111320d5427284b5097214141fa86290cc21bcc38c869d1c060e4c6fa47199bde0e4c6fe46f39bf20e4c703469d8b82100c4eb8965141a27b4459892b04de14dc1e68197057e2532330cbd717b62f445b68b630b82100c0f6892a8c5318a4330839117762efc5e184030b82153c5064661979a2ed45e290a9179118a61d5839f18ee37ac6f28dd7184e379c0f684330b8224ca311c4b707dd17262e48441088e22ea2e4ca0b088a22d22ced19d12920e122b9ce5d1c51150e775911f226d11be09c816488d741ac0e64469869e1dfc1d283a117a9119e2198fde87c315ac1f0445b883a102c6a34429808a02d21ecc143020d0f568898228871f41640de436d88d2119c2144365827e067c2428168869b05f474a416b8b36164c26640798336) (ReplayFast.packedGroup 6 0x314319863106de463c8c34469802e0222209c0fb002e0e860308088870318ec12d437f8046007c00b8f1e84ff021c43a40fb81f611a41d1838108d215541bf80fb09aa079c030834908262f9c278850d0e9a1d5471b86ff074a2d8c13f8bef049e00141c683a106a230ac61b84010c5a026461984c721cd104e1c0846901f613540f3803b0dea0d441c683a107fe1004209862309e242fa311cc7b1916321c48e8c9088d30dfc1c080fb09aa079c2348fe7185d11a626a81e706e215442348be309e214343a686bd1c6e1c945f6827f21f911a62a884d5007606f41cb83ad0d5e1aa437f866906a214341ff8401082613c463e8c8518ee247463f437f86fe03ec1d183810c4611a42e385c118ae07bc642446987020dfc2a880fb09aa079c27884690a19188e1c0837f0aa2079c07d84d50a2611a620a87550dfe1d3471b837f069201840d7803f004a0e0407d84d503ce0ec41a8839708d23a245dc8005013e093c5b84469869201840d7803f004a18b404b8c77195e093c002437f869201840d7803f004a0e0407d84d503ce0dfc64184f10e0e1c34287874d0eaa1af437f862308d11c362e385c11c4e07bc703470787020dfc64184f101f613540f3850d0eaa1bfc383846989aa2f2c01a839906a237a423483ff0802104c6fe891d1c0d1c1e1c081e706fe320c27880fb09aa14343a686bd069201840d7803f004a188e31680971bd242b465b437f869201840d780fb06fe0e945b6862d23910dfe1c08555069201840d7803f004a03ec2b081e706e20e941bf862d012e155426a84f10a1a1d5437f874d1c6e0e34659824f000a3f921bfc4d509e214343aa86ff0e9a38dc7488469013e026c5ba8259049e23fc002821706a22e7c1ff8401214a2f443868b8e81f70e041b88061069203ec6368dc509e20dfc65581b304fe2ecc2678c25007e1ea401244cfa08a3d5c84e437f87020dc407d8c6d09e237140f3824f06fe30948e590450e9a1d5c71b86b1000a06f21bfc37101f631b412783811b8a15542b081e700c20d240d7803f004a0dfc5d980d7099e23fc043880c86ff0d2403081af007e00941b88c6d09e21584316910b1b7e23fc10b8d690b8e1444883874c84ff06cc0308349007a1c1a07dc0fb06e209fc0d9837f1842188c3b9c391183d09fe0f383810aa203ec13f84d109e214343a686bd1c6e1c941b8837f17d51c96127851921ba0024114462386e2308403083490c5a2d721bfc38103ce154426880fb04fe13c4286874d0d7a0dc40308349035e00fc012808b06fe18b404b872510ca0e443b9862290cb36e48568ca686ff154426884f10a1a1d3435e837f175a22dc3d48ca686ff022c1bf87a9813e3a421bfc55109a213c4286874d0d7a0dfc1d58b6f0ee7093c114437f8a320eac5b7427f86e201841a48c6517c206bc1c88c630c5a09fa0f7c2171f9903ee1c0855109a2079c1b88061069207bc01b81bd0d4e1aac35487210eb619a4289850d0b7e12ac278853118ca0e441d385f90b82318c6348c6f0c5a026421084c7036a0dfc1c48c6718a60ffc22980fa8c4700f403083490c5a009404b8ca483df1344311909d037a2d9c5d6802709e241143a68e37000a0e441278bab03de2dba311c55109a21aa4334850d09e209fc632438186e211741b883812396079c0308349007a188c01287a90a6606cc2b08dc31ba21dcc2a9916b0eda1e641e787c48f5306cc3d4825b04b218d47b447a9882a1dce0d985611b8631ac6e88ca90aa6093c3d446238132188c2578dc28c47188c2f1838d1be9188e4a78e02895f178c6e8438180c20d2425781af007e00942678381069201840d7803f0c46030479b88a88c4700fc0448561042e389c09785099d4e1f4a267ce1d045e096222ec623099e2f5a1c0c34900c206bc01f80250ac2079c1b8845d07021424267c623099e2f22284c0972216026447f85e321e50e061b8834900c206bc01f80250a12117410b838101321b4e2f1894f1b85178e1d186d287030e044af8d6687031584410888f0702045c8918445226e26921c0c349035e00941c0911911ba254a2c5c6590ba90e060e281af06923e7432d817b02fe0cdc2ea823b09f216c42d680a107020dba22ec5610b16323404b910b08ba32f2284c34900c206bc1b885091e6e162e3118bd68a130d2401f81af010e0184012856103ce0dc479b8e91013e3c5447f90f3099f188c1d18bb0895f0dc46118c2d074630e20f3c371026e457c3b983a303cd07be0d9809f0049079e0f381f303fe2f9a0f3cc3903ce323209bc3711392079479084cf09ce04dc0f781f3095e320c64285510b8200e41a886f90df619a43ad85090956480462e82411d1112be0f781f3026e079479084e7099e0dc44e48555095e32442e0803906a21bf437c87470cd2162a257c3a3026d07be09b81ef07c332341d18c8083df0f840f78d8103ca3c842738e051c0604dc25c84cf06e2272401f8061011200e41a886f70dfa1bec35e87470eb6178c6d285fd1cce3c2c6fd858d0b7e12bc2b682d92402350c75b8eb304ca04141478f471295178e120823b179222dc65a43e1826e079479084e7096e133c1b889c9035e01841a483a31c2a00e41a886f70e420e941c683a117ae37d470780990c5a439c1c480f51c16114c1f0413783ca3c8427384b706e227242b0813703e6))) (q (q (ReplayFast.packedGroup 6 0xdb620981ff078206f47ab85128667092c19882d884ab12dc815413fa1620a8414f83230496091c118822d04aa45840c6813f05960c341878333029219042f6836d222904fe12582d9027e407c189815b0efd04fe2e683a120ee47e4189813f0bed04860308f18823b040c090910f06e2083c062811d03ce104c1dec4150a650486062811d01f6005c0308121077a0b5e0448ea723ba0b5a1decea7018a021c2b084f91016048416980c5023a03ec1b18087003e0dc41de895307e2415c33044f9810e031408e80fb020615841b884f9059e1f4c221865912a607dc24e848120ae091c4c68e9089f3021c2b08509088a3a9c407437f832e065475388348243031408e80fb0ac20dbc090808705920b344a74121818a047407d81e70ac20184090436f91e2041472e4121823e005c09081051cba1e244984121855e23c42d98930823b085488f40c58ac23a9c08e80870fee040c08e821b03a20dfc06284f90242007c1b1836f0682159c8c083f11c9210ec0bf863309491e2e24f849d0f0305fc31a8e4886df031427c8121003e0474081821b03a24034043808510ca01841a4836f05ee092c05a8245027209540cf818c89f30d24030811d010a2194012810304360744497822f05ee091c316836f06ff26bc713436f8206047410d81c9010e03141b1878b1d4e15841b8837f224613e41b788290fbe3f1441a44f9915626e47e289ca86ff27fc072885506df0f3c6b08d8304ff0e5c6b9411d820603141b1811d0a4238a47328105223e018443b827f045a3c64123427f90ca040c0308349010604de4658024823b03143c58ea700c2079c07d9137002e022409085610576389c49c827f088e04da062c78b1d4e21940308349018a18f48cc854b0d2e447c0f380fb002e007c4d140c58f163a9c432810300c20d2408e81e701f6086c00b801f018a273445c83211e760dfc08f84f9050204041b789b314e61e024e6c0c5023a040c10d81e71d4e15843f989b3138f159c12d40c5823a03ec00f80170206086c0f3878b1d4e21942b08061069203141b784f913473cec45cc561112f0aec7138930818b26cc1e380c50fe50476782811d1c9a268c88f411d823a0dc408188971172271c60c8c1113930e8c60a49c783fe359c6c083a31b1522e608183711f3608240fd8c23074630b244bc78b020615841b889310783443c4af820e823b3c141e081c90f163a9c2b08087134607444d78e27022e0474368c445134904763ef889f112e22e40cc811d08821b444588ec70dd23e548c2864a935f1e2c75389749347021c3c58ea70ac2253a4a9c6591e5922de087819f01691e2e4a98085116e446476b806106921e2c32c907711ba402a3c5c5d3116e13f480691191dae21941a4810f0cb205ec0be817f0baa47e483b849d0b62402c3c58e490a4a05ac7e78107045a0a2a4afc4150ac9254e45b91191dae38a432c9076923b1f7c136889e8fa31f44437827310e922de0308103043603ec00b878890cb06c401180fa877b04841de48378baa193c2d248058aea0fea330c3851d2114fe04f82468827472c8e68c2509a2308a1d0c5910b2e1332151c30d1dd1083e10785552235083e6e185531ba1046632d866082073a9c1d08561111e0e8410780870826158408c8f2109ce174c08181e701f624e44988447024204de4948eb507ce18cc21d4103810e447c06181030a7e08f44544103810e447c71483710546040c5c94119810e242409b82bf0232447a1d0c4130742174c41b81168743083c0438fcc841f104c01f81af0ac201841a483a1042603ec75388651c4e24744ba85d309ce083c45b88050d9616b42c5420f807e104c4328e271d4e0e8403081af042603ec48e89750ba6139c2b087d3134608ec3118327041d2476713801f0ac20d2489b8f3b09f20dbc09789b30fa5219675383a1042603ec00f8413007e06bc2b080610692219448e91371e7613e41b789b3129f203c8d387d2923b0e842b0886522463a9c10980fb082600fc1b88061129e247431983a1042603ec00f8413007e0dc479680b51725253e89181af038a254c4a787d292a7448c08b81af088a202c4a7c9a3047a2e4a48ec12108760f9c47f81af06920714365836691ff203c3e9844703ed219675383a10426104c43248b7856a083a432c561021e19640bf85d50c7a097c3fb43a1807e0e8241bce270b8e3e642e285531c091ffe13689088f531ffc3d4827104de20da3d4c85504da2782386ce2904bd104e030803f042e104c0444707908e24a413689d48deb09c413989168b7b06b46a14413882616f410b84fd053e040c06188a8820701840618323007e06bc1a480e922fe063401281030a4208f43b646239c36465a2dec413018607bc10b910304be08ec31e86350b9e3acc16c4413842e104c790454d87ce10b2209c217007e018404482170826477416c441383420c740308217223e03ec00f81ef007e06bc1b8834908261534319865b06663dcc16a8249055e039c8a0454d9d6e068425a833b04820c14311854d06de16c42de82d48c47188c077819b03420c4c124454d863a008c00f80170ac20d242e78f730a9a188c4d78ebf0c820efc748462387823a422a6c4b5097212dc1b7854d087619041f885f68827085c79084b7096a03ec00f8061047a08ec209917521e23acc74d81a101de) (ReplayFast.packedGroup 6 0x1d9448e87be8f571e9c135853711360bdc3dd87ab0a5a479a3cfc89b061a232a188c89b061e1ef444d87c106221e7a3e0c7a70f2202e432e826b0f7a14dc44d82f711721e7432691e71e6647943788715073e269a3dec14b11951e663d380b911360bdc3bbc8c71e65197646587770cba23c23bbc4c70042226c188830d070e0c243cc87c50f7a1f343bb87c112321bc4373891d0c4a1f2a0ecc0a703b103360668024800300040058110896712cc876417588e614d40ba4a398c8a14b47be45d18c7a18d42e84703890212840be8f8486931c0c1a4493f8aee139c302828b002e074472245138aaa036403b867b0eae144628984a70a211c2e015901089eb13d449f43a18e1642021a3c34707410f061a383c0945f0d1c74646cb868e1b2a0b5c34702d518b61a3862c94370d1c798446f868e11ba48dc347123504e61a381388b5b0d1c2d64a19868e3cea50bc3471e4528561a3916694270d1c86a48dd868e2372060c3470181283e1a38fba941b0d1c7714a0b868e3cda29ec3470a791a361a3868c8bcb0d1c2f24a09868e38c2503c3471c6501ee1a3807a804b0d1c01244cd868e1332301c4730a6a14b432285dd02ea1e1c30149af8ace0d048e891fc929319144d7432f83320cba48cc6471231157629b855c86df0c941b7422592920892421c2ff1085281601d90608827196c20944618afa11824fec4d7241d255e0cc89568033006453149fb803229ea4fcc019145d27de00c8a9a93eb006454c49f1803229524f6c01914d927a600c8a6e93c7006452649db803228fa4e7c0191539273600c8a8c9397006454b49c780322a7a4e0c019150d26e61a3824d0f4e38724d7c26b1c7d268e1a791ce9303081473c495d8c8e45923c9c76d22511dde3d3877704ce09ac3e047778f261e9a310c1990d061a1c36286ef0eee1884197c267065d25263d3826104ca1f0249cc6531e95248600c8a748a731bc438a85388c5f0b3c29942e38c6a3daa14bc2590c6a05fc74a429585c60a5414b862e923b115c24286311d5518962ef847306fa1892330c52d0332198248cc2fb23c901be15f806e914f0f4c45347a78f4e24568b58fc3119618d4478ceab231606bc0d9902691cb04b47f048cba346462a463c0a3231522e6188889a869b0aa415386330699226e0d781b3048912be176817b095e0bba43bc405082a358a405c1e5101521962a5918090af13c426b81ed0a1d20be27184d518051fce01c87f2905307b47f044ff8b5e13fa3f9cec306a11c1e17e898e87e70fcc3f946f593420bfc46b40db8e0e1bd406d87fa827f193478e4083827e020a3ecc3d3079a1f62405c1e115cd1ffe32b8e748ff3195c2e747f1847a088a3f4c6570ba11f4671c8ea08f4b16cc15647a38cb60c1419b47a19a4620ec68547899dd218ac05a47739b3e368c6cb83951b5d0c1e390876f233505d638a86e7079a0df40ba83068d470b0c89846618a6a226a30fc4390c6644ca2fbc24b048e0c1411c455d8c9a09a42ae45ed8b66162a2bcc5b30551145e71b834886ff174c08b41a7834e137428b86a31cd50dbe1bf836e8a67196c19b434989e61fa20f4c2d703d10d1e1a3834906e514860ce8f9c89f3111408b44bd8c7a096a257c631067511a60c1817d02d11176067861e8203181443b81011ca5104e165833687e30b2c2d982ab02fa3a5a1e0c4b509823cc21dece2913650dfe17f88d086df2604468436d8af20fea16bc949224e25720f3c1e7120908963d287a104d21e8a0f3c90904d223e20cdc9050fea099c47c411d87a60f343fc41038206047209fc7d104e209bc3eb41378aea169208ec98b0ffe2082081c103102e09c4482410384de09cc3fa40fb90ae09b44f140db84de20c2062d157111d020e48e887480c3193c2ea402780c20d240818865023a009c0418137003e009c043811d018a03ec27e8ea3053e036c1ec85210682393206dc0fb018a13f485882a1023a009c06180870646219408183491f2e0684074819b05b204ec7928ec7049608c406d83128277095c12340fb823a009c06180870106031403089b304be46641b782d681b70e8480f402782060dc406d802703ca0f02013c0610112009c06d855506e200f422e40db804e158407d837f01b61f7a07dc06101f607940138371027612f4044413b83ce0794432810300c20d2409d8f050a42159c123862d07e20d2a09dc0c5023a0ac42b0854b019e1db47638225131a3a9c3ca8a6b027620d43f8882f10ae3e2c897413b84da27044f188e5231a11f409d40fb804e0474062856101f608543fe80db01ae0f3c09f8921074e3a9c2a580cf1c9a1db448c8ec7131a089448a879514d624ec463917b027504fe3fe83cf12423a9c2a580cf1c9a1db448c8ec7131a24543ca8a6b1276231c3238fa481f7009c08e83710206104c07d801f027e0484199c333184a0e34615433387461dca09fc01f02420ccc09f83a30722318c2788037218104fe1de813f18d90cce1de84ae824326cc8c089c6804f03141b881030826009c0f282150782048419983bd1b850cce1de8c65027f13c4810412197c630846168415007213c48418350804f01842348121023a03144328371020601841a480fb09fa3a8c858829101120054013824b048e04fc1188331066611742df856106da443c6058c21082a3abc383816b1861)) (q (ReplayFast.packedGroup 6 0x158416c83731d960104125831303060b5c1568896830706c47e3818305552a2e116831290132ac460a45238ac220242918ea7020521ae43589090fea09ac47c486b90d6098c138894690d720841328802901300fc7658a8a8a470e64020808900be3a9c2918ea705b220240f4878d825e21aa291c659093a214c49191050f1a174a28fc5230a3e172a3c6d07705a10fbe32c849d10a644141e48387070a12dc24083ee87271e345bf839317112dfe1d5839116fd1e365c08d09073e34621c9c3931a1d189e313878c971f18f45b14b77a192398a2f8d181070e0e142f885ca8a7302e429c43bd877a3e3a5b7d181096219025b3cd530722356a56fcce116ee336466f8cd521722fca3ddc7bb19812a2e54580889327264c56f4147931a051c8124917806e41d2489c913122e0bec4964225922a08925b1c58d162a246c1f948f584660092470c8e111ea0bec4714b5d8822105c6924b559892341466387bb1a252cce8e98cdf0b82338a591ca130791032e06588dc84bb3f2402f8fc70186097258dc5b714312c5600b8efc9473447c27e8792945f3ed450c4329881a0ca2289c20b0a25239e0cb88e688df226c237462188e628e2133c2670c41283e7e18a2e8d9712dc365473d883a1cf2346c915141d08de48a868c818f031c11b49a787a2269a589c45f083e12dc1c4801f09720fea557c08500fe021c010802490c7103443148e78a6e239a546c27323cd28f61ff80c48d6707e43594a17836a285a3cdc4f10f35131e0af8159098d20265578cd887332a3451e8d0907322e0213fc809074609fa404cd79071a360a143c141050d1fee40487fa91fb401412347fb922e1fec13388fc953f15dc54f4b11875a3452587c2ab22de282257ec4070832372a573cae717123bec5c04ae795ce33e41d88d1895cf0eac1d28cfe95572aac66c4ab183fe3602557ccd707262dda50cd16f14312ab67348530955733841d18cd2955308ec8c14aa7861608e253cc3971ae90a1e44d828705e51c1e2bb91f68ca30bec21ac64708690a1e11a828705e1157e38389788a77402c10e43c1940e10ea1a3c6510782157c29d8346813b027411c436780460d9a44ace0914f22252552c1fd18691ade12786b695470b0c08b45b98b721902550c65707812a7e2ba8106953b0e4459949c39b4e2e941d88d9093770e8c1d58ba2918f0774439d0091385069e1a181a68503134c4dd418383b60a0401240a183060284504457b85e605042bd82ee90df231c57e42c1822e0b14160888690b7216c43c886f108621ca54dc391177d26ee0fc89ba865300ac1944a9999064724636436986d2009254bcc65072e31da4b5d1d912d52a561cd8bfa952733c457f81f918892a4626990a0868f0d1c8824a8d947a0e941c68b7e951313542688cfe950f16dc15744c989920d9c21f49bf826a26fa293c6390a4d2a162d685ce8a4f149c2db48f18cb623c2541ce1903b52a0626b810a86470c8c12d8e4900c629ea53fc06303c129f6013837294f7270c0f04a79883a38222dccf610b72133253bc8170faa0ad44094065864613d40324a7581a601da2ddc415082e10446e745b78b7616dc2664549849a1e9c2a4854514e705ac8824a6f90a6174a2e5c5cb0b9a1902536cb9d0b822e82534c1071371297e52f85c70b8a36d2532d1511731298e19a833702fe3d5252fcd5d0b82356252ac21706f11fce0968b1a82d306140bf81688f8f105409691df0fe61c0400587c6949f10742b24287850e1332526c1ff03fa2cb2525d1f90999292614e900a9377013c27890488c2f021c11146018bf6180467a413789ca108c09b45e590361f5408487e687d30fa45b184d116c10fa626b84dd17ad0af62f286168317045c15e887a830340b47df40ef8302062c07743d982aa180446f414382860f641f48189141d06b609781ac81cb26ec7fa80e484db098c1368940948b13840dd4a43940e10e22bdc57b051906b614981ac9483041c0604145828a05040124a3f893e12740be8fb8947b2dec67c839319ed28ee74c892592e6343c1c68cfe823f047c0834237846e051479e48cb836e232c0fe81ff16a92466028820d123124762698e34923304ac01580749223139478348f18b66454a465cc071a52081458648c785623e8487791a8801f134c00748b98d5219a482047cd825a1f320f5c02d03d63ec23e6c4df1e111f2e2b6829321a2393c82747c78cf61c2a235c0f9068606a4048846a8d4b15ac35247c58982168a200c4010ac91f0e016804f03d601d23e0c2211d951efe35e8ee08f7b04bc48847bb88661e7480c8fd88f63092c123823506251ebe03a87aba16a04323cfc03912491e762198e628f3700dc8d9479984d22f9235cc6850d711e462e0906c8d0b19e4385460b941a28ba2c6c0151c79131e01e860a85bb15b426c85fd0a3216343b786bd01e60b72194c12b10c5008601084c70f7500863c880210d0a0ca41e987b0865317e43d887990f4e0ca43cd479991360c343d54777876633fa32ec6450a5a24aa29cc64d01c5131e45c88ca862310941bc40218f2200841e787ae80431e7c3d38791017219743de889b05ee00843bb879c80431e7c188865d0f2200843d380b904d614dc44d82f70f8e1f0c32691e71e6647941cf85388043131c32e8021070e226c3cf87a70f2209ac29b82f70f32) (ReplayFast.packedGroup 6 0x211c1e789ea8fbb11043ee42e384b20b8c12d42838506242a4e8c3ed09790ebe1d780749197232c61d907115b10fb611b83ed138910fe11b843f138b26e412c425784ae23724decc491a2e07e4582497183e6082c578496f841607fc569453b859214ea4b3c20b03fe2b324aec6591509255676e84a492632fdc67e8205160122ee4ce88bb1309246e059802485130a74144489585420b4a2bec2fd019a15f444a441988323662485d065119124060e8821c83bf078c16681de91c3095454382d2897b09640c2818914d10a1625e828491a3447c1ba483192460bd22afd14917fa345c1028b048a93152427bc9b91c910f2e6008d21040a2c1a142c23704b2062414289b886df4214832838880c7447c0ed84f700c60f2a066c36f0abe2342064c0c9019920b67eb83f2887716e421d47ed90621fb417c882c84bb421412e438f89e20e3a464ca09055d22de46b8475133522c600e906e88f711ec23c88c88afb42142c082ef05da15f489e40df814e037a31fc535114d00d601a8b5e8b7318e431e863f0b7122a61d183911b1d0ff602784f107f922862e285c717b118de31b8d56913b045c4c282b712e111de47189d308ee276244bcd891b1a17fc6c3488399ea33cc2fd8cee908b36446ce83971b4d20fe577824f15f10e861d0835c8f77259c40b40a1831202823bfcf91210a44821cac3950efe0eb453c43959ad2361c1ca8d7887fb3bd428643bf877e0ff23bfcd650736357a37ad17f0169150605a913e8197150406546379aa20eb46ad462989b62ab41a842b3856624022ebc39b1afd16767fb81bc84ff09fc6b491d51ac1052600e81488b1f35dc2e08d7a8b130e7c6b9456f825a2c822acc12f1db1150e1ca8d0e89f7105420b8d6a898f153c28841498036052470c44398b6e0aa21f9c58f095216221d7d0b500050ae66c08b21040a3052159c2b9110e0acc44142b9857e0ae44b743a58c2a04da033ce5d1c5210dc21c84fb00cd04962a181db223e07740928efe86430e946cb42fd8dea261212ec25d11c2276417e89bc85af11e44ae41e98efe16740f4425d91c20bfc17c89c4844b21143ed8445109107a63148dcd07562eba0d3c3cd0ab1067620b84051c1905860b0819d08821114445419d9142110c4eb416193be227422389d0817f27744f08445113d02260b0815b031901f64588cde80b7016c8ee805b017e163401e88b680bb02248ee805b9d4e02fc02d807d0a02067402e8225034e282c16c81e90c6e3ad20f4c0bf01d2039c0f482bb0a0202ac1128371007a3e5c7138a4312623b2c16b41e98642467c7b641a780b6140402e80bf00fa02c416c81a705763f1c12e83bd045a08fc2b38e27230a2d9c6aa41a7817e03a40738fc90a0208941f9405d817e016c07380e900fa14040ce8371007a0b641d781a700ba0aec66f8cd919aa310c67084c703d206bc44c8a0b07fe3e5c8cf87bb19b50176055805d1431131e2a78f5f12621d3421890a6834f0b641d780bf00b6039c074807d0362282c7cb919f098e0aec7e3825d1d72336c66083bd047a159c276856f17e6338466b8037034d131e05f805b01d2039c0d8807d07e7282c8cf80ab007a2c3c02ec6331d69016e75380bf007a022402d805f0b1a00840ce8371098e22a42d4856107e6096411e82d900ba0b5c44b44c7817e00f404482d9075e401405f84c721c1149e31e8526833b067416a833d14fa03bc0ce82d515550c3615180b4833b29f40ce85d705b203bc555419d907e02fc01e8089004216345048b15061a401402d803d033a0a6c7c986330c6a445c48d828f098a12e411c8f2104890c3641f80bf007a02241869004907f02fc01e808900be00842c68a09162a0c8416c80ef107e0a9c50c8cd3051e18e44859005017e00f4044805f098e3e4466e823d083207a42b28bf292170c2480248b18a9e338202ec0bf007a022402f805d0b1a0ab45178b8e915302fc01e863d1f6a2d8a44ac89508362bf242bc6590ca61682132c26503cd147e28f816a8eef091c545824a8a7f07fc2b243efa1ce131448543af81de29721c3cbf917fe433c5f8426f84de2dec3bb8cfa84df09bc1d683af171109be69183b11709043e2428fa8817f02fc4aa8ecb0a7e02fc4aa8ecb021e22a48ce8386821f02fc4aa8ecb0ac2043c2c68041048e1494044805f04de04841f7410f821e34644aa83711a2e34145c08041017e0ecc68a88531a36003c689841f16260d52138c5e504e2031221ed157116109be2c68a73070d099621e826f04ca2502087c561017e043c4aa8ecb00822ac456f919d10ad2b7e2c6808900be048419e83f29563043c56f8ab11cdd2b7e4aa804106e23b2c087808900be07a419e8adf12aa3b2c08780410112017c0f4805d01de1e944804ab1867a4774077495594fa2b9a454c525048d17de20a8cd287df091c29285f6821f3a9c45491dd021d0efe4aa842e821f22a416885b3064202fc2c6810f0cb212740bf8b6f096241dc1df837300820fba539c0271f1e0fca454cea705b1151e18290248a3b14742a38a7290af159c1234285850a0aba3c6c04110a5148e29183d3079a2062291c821079e2652282c20903f630b221ec98b04c2251a160c8570307135c83940ef85821e3205fc52301de43c48ba81a311523ad428291dd1d4e397c05f80c30c66194c1c98027087a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc58c90f50d5e19e4096807686df0dbc2b08d4d199e021c10a8d451a5e174c2aa85c710a90dbe2b082ab181e333c6a681ff06de2c64043845b0ff90dbe1558c0f199e35340ff90f510721aac69c86cd223e3514126855504ed0bbe26b88b903750aae1558241134d0aae6a6836f1a5e333c6a7855105de197c19a8533066e05f431982ab22450bbe2458b9106de34bc698823d0086244c7da81151e021fa417780cd015a2c3c4ba4913999e353c2a8836f1a5e136e193898a891702946a7445b8aaa35121b7cd4f06de34c4120897086df25b458c8d4f134e3534268836f1a6a42dc22d436f92da2c646a7836f0a0201e4667820b0aa224221b7cd4f09b6269c4b68b1906de084422dcc55199e1544359823d049e327a1b7c04305ee1d4411e84b7199e082c2a883ad072e352c69e80991ffa0dbc74780b508b61224245815f12263d7449449a79a9e25c60528b908f3f04b420a879e92db085c02d46e5842e01e2360c971191d0c0e36086e5060523b613988ed12ad25564bc8f89131122164b682b51109179e2f38ea88b53222c08b82c3130903260648f2886d316a41e08368816702cc1aa493d8b5e0a322cec4dd0b3923663e284e714950af625f84b71eea0af23d4c1e50f5122c649e85c70b8a30ea25cc4b9096a22c483448319d063eb47b746a5868a1a92197c831065d1f261be86830e22269a38ac37d134d0d8e2d98890865f0d8c3e48f69079103864a686f10d121c5488880e0817b02f4197483186c618d44aa47b38f66016c07640f180b603c2416d16f055215dc26647038a3208aa279c82d14890f5627983d4894312041f18703094218e48a7477999962bec1028bf08e330614130464385420772311cb59156a08145c342dd85ba33c217aced31645075e558820b03e62b82060c1a30ef101e607680b11e7e01e43218079043a03048ee8e20818301e4060889b010208744cf8ebb05ea24040eb8a0b023e267c2fa8eb50c620bc41bc843d096e40a217ad1dd05a503064cf823f0c460b2418980c105e9188e03c86230c873a7c29d83768c4720c4189443d883e0d52140c63b047e3c9203ccb8f1d7601e205fc551169d01e64cf8079171e03b410880d1016208f45bd843d019a02fc6758c4515fe33d46788e1b050102fe0768b8f047a267c05f843d85e603063188eb4817f2e3c31180ed008606bc1088079016208f45bd910301460ac428081a323ba3ad407886430c6617d40608471078202fc21e819706561bc434d826911b623644be443d8a02223a05fc501017d01e65c78ebb171e03b410881e50e32267c03c861d01a208f444c857d087a2e8238ccb8f01da08440f28f3f0e310a0601582808e33028c06880b1047a124c44c9085019a10f47588719083a33d221ec5010c4628f421e4ba1a23a1c625c7c24101d918062ff86011a552dfe69185fd1a492dee246861c96df33b46798ce719e2003c67a43d5849e01641ea41cf89e2073a418c83105a510f6280843c8c3318d431d86188aaf188c2ab4837906e174a5b3d1c5184124c64b3893096c7084411e825885bb32646948ccb19fa349c20e82dc967306c403480248f8b12d43e246818d02043238ccaff188a013c6728aff0e3233c2591cd2716a607c46464afd9f3633846c581ff18312bc6060816e830f061c0c2919f23250a1e4b7828684d3252c4d88269131d0c7618e90fb1d022a0a575d0af00ed2b7e67f8ad98aca3012569cd011926331416e8cfe84c3062408380c88337066c1304acd824e0b524ddc1f91a510c864dd8320953b2a7459c432186422ea24b3c967229527764ee820b03e62baa417c82f17ee135c67e43c1803e0f9c1e04aa583a226ca12fccfb0aca3002032c06504bd218655a81f916c9202686c88608a0b105467c42038406141440442039a2e2ff41018cd8850f2a945a74239803e0a1c11c4085810a0862558cb2d03e2317a550c1991f4e03724f9cb33022d09b68d880b4833709b40cd42618fea205c13088028f8727cc08b42b9825a1f0a100c2b904022d141018ad0840308341008c2c8137026c59149059206243417d8904945f03e42038e5a8eff19e400580748e4b07cc39246cba00a28ba2b3c5670efd130e2618aa0862f24543654143922a050a14ac3170529132625c84c88f7b10543de4781866e1e0419a4aaf957608145e4446f833e11ba0c5c18b224609ac8924aad842a0de2524ca490439290e0e89136937326e451fca0d1c9116e631985b890df281c8d747a980b621ba2c2c5850f51281e2e285c71c0928061e08a07148527fe52f8116854f0aa4153863323850a361468287051527ce46982c310bd24ee87f898a90d322fc43482ff113d213e1e983cf140111768718e4902d202d2031ce2908ba018a420d0c92135187e30f8445107b20f41e983cf13fd20f642a83cd1081187e30f83d3079e27ca30fc84f079a20f221bc437083e28fa21bc61f086d0ebe09683ae900300c401b8b5e81f7200407d893a955738ec5c3425783a6095a46ec1d311b92a2e7d580cc950f33c42e08cf4950b005c53cd069098241ba539c0c9079129a60428aaf14bb08bc4e24a438c6610ea517c02120ae18b2043c08700b5282610a805a9103194c7664827904e22024f5c2371db627124efc4af05e617bc14649dd969e07c464449d3943e0f44501490b834e) (q (ReplayFast.packedGroup 6 0x178e85b84e9212602cc11e82411d96011c2f185ff059202d482b809513bd178e85b84e9212602cc120823d210a011c4f582db1d96079406886e510a622641ff84230c0a17cc33a85e288d700ac02784f108d519d633f8675107e2d445a68155119a115459f4675805604b403b8aeb0cee093c34886748cff2bbc63d8c8b190e04b422a815510cd17ce1a585f302f645f233accbb194632e40aa908c8c0b2c2c6798c4f1a46347c015804f02aa04b438580f90f5517fe4f582db03ca288413687f71616326c6278d0f009e3a8434286c284db045413645e3965e328c6308da30fa222ba059c4e9047a09040598f910c623a122decfcb002e18122c2c6b9115d04360698029809e170401480719de614c2006c5ff11bd002e00680710012002c34080a8801b19dc33a86910cfe0034086458181a603645e5456399e605445c4406780ce28e2298c1f9123914be2fe91c68993010c1a580990e5602d2230c46102aa05445ea44619752054c6d7440d82a22e021fdc12d15fd0c06371830087df2b4c67242538a6e094a1b7c21300b503ee06d858501f50c1e2bb9096814b08041d580a5076637fc4298041008e2d14616812d09ba3ebc68b40a584020eac70283ab014a37741b88b44814b0c1c20b812d07560ecc1b68dff1bf63cbc22f841f185a160483380f701490c1e1d5840d01f204b48338c2d1d96079468b8a750cee1a443c1420188c22f3c1008b61060e14b429783ef11320ffc023885317b203e42b58ecb07f62edc21983df0e461c143ce8b6b216e084c5ce836f157d0fee5c38371179215840768abf01b204b43ef430788c22f3c1008b61008e0c1c5db837117922afc1d38bd310a62f6409683fb09b22e9c765823b03ca2e1c5b9855301b2146403b8f390a610c1e2308bcf04022d8444c83ff008e0fbc4298bd901f213642b58433060e0f7a230c20116c23cbc1f7cbd3074e2f22100c36d17920e9c5e98201179e0e0e589841f06aa005400b83ee84032f241d38bd30ca62f644298041080a2afc01b8201036e0e0c5de420181f21abc349820086db03242644201825a42ca064c0c9072e158c0e0c0c90722178c7fc8e0506da13740e0841f20aa37ea0e0c0c90722178c7fc8e0506da13740db8e17096a00dc20b81c1168a0ddc09681eb190201a422b81e50402202c83782910b79115e01b8a451fba1dfc35741c181920e442f18ff91c0a0db47178417006e385c25a808706e237743298dfb08ae10c477581c11b4a058c11f90051a2e32d443e8743228632020e0ce05038217f435386ad0cca1d1c73183f3190242c443744579df211841fa845720ad1b4e49780b48ca7137482a436d86da178e064839b072237fa1b6c36d0da5158e1c88dc287b3174c7ed436d81920e442648c2d1ff23cbc7028dfb07b22d141b683fb81f2406c73343d987223cbc6fd80f911320ffc7fc8e0506e2377421990910ede399c1b6c2411b4903260648de6822718741ec40c98bc613241d38df11ff237dc26c8417019203441b688991852021c01b8e6b167a1abc096869300022b52064c3910bc60e9c6f88ff91bee03246148f2f1bda044c1208da0822703e42b584171cce1dbc3ba87210d260f7c3c18433167a0dc46ec40c9806e0e442f183a71be23fe46fb841709b2011473586af0d26128c6f6841f1c5e03240a5811301ea12141fd40c98042415c77c80c90ac2242a251c6ad0e8e1abc01b856b0e4e042a1b6c0870722178c1d38df1083e37b41b68ff91bee2cf40968767185202c41208ebb0a0209046d08d0d0aa621a21b6c391074e37c42f1836d091a03447fc8df709b2226470b8c29010e12d459e8ff118f220e40d188e086db17e41c885e3074e37c47fc8df709b20db430c8241047e34346148cb10aa614642988a370ebd0db62b187b91ff237dc0228a8f20ae02d490984a30ca612341b6890b081a37b2264c4c907562a6a264c96b1791131626284c891c303c478d4639913618e21e0c0170781061e0bd81868faf0d3c51d457d83c213040d884b5147e076a2bdd0cd11c10b8617b857c82870fac0a1429585c20a52141c89b050514ee29d822289970c7c2bd44c989961322311c915137117562cc91ea8b5f12048f443898b5e17521c1cabf0c4607f45b0409b8712026c1c1418f831e06440c987d692030b4c48082d89497111c08b40c381861a324e1c24b154e091a4d3cf9514d63d4c1aa40078e9a19940034835841a171c0988ef68aab155406b883492e3079402d496b873e379a441ce1102a62f62300c1531731179e441860116fd150e1d685428a8b15142f34929810e086244bc8971aba355c2fd8d5a922712b4254820d208d2326208847e917307e47218f82855f232415780af01d5079e0cd850103cd0ade08b8977056e263a438c4530b0103c606180f090c701e416c483980f2088a3fec12d10c5190e0078d7c8b1325ac2c44639828a3bba2c4cd830b122e62190c3211385149e31c863310e6190a085c56b218501b6005806d02150286050852705591fa619388868cbf174c817448b879a21c21b7c5c506510aae1558c0f006e0dbc62a8d4d09e20aac60781ed1a8a333c0c1c1832089116e06c8e7a86df353c1558c0f199e35340ff836f1a72245c6a2436f88b60dbc6678d4501b20dc458c445b9a6a0e8c6a2436f8556303c6678d4d03fe) (ReplayFast.packedGroup 6 0x9b600a826c859f135c1c742af861208b40e9824485070b0c32541d3842207140e181d282db067c2478f031eca246c0b6426d803e29720f9c8dd141d07c68c883d30dbd075e0f2805b005309b40eb802907620bd2014c1d704da2b740f2802905060abc0f981f115650abe14181d7005209b456e81e503e22afa141c1d7005209b456e81e51daa07c60218fcb083a1b020ebc26d15ba07940eb820b03e23b2c63541d784da2b740f281d703e63b2c57141d795ba07947658b36805309b414182af0052075a157c26d15ba0abc0f9824115650abe56e8241157d00a6141826d15ba079415781f31566010c11e875105ea3f2c56d84b70aa20e5c1d686c10a32480457289dd0bfa00a404c90e715d10abe141826d15ba07945768abf00860bd47e580c9075a1b0411e8751013227742fe8af7096e04841278e8f1296121c4a1428384da082c0f883e084db2b740f282831d963b441368d27074626f2136c28303ca2b747658ed1082a0cfc37d875b03f20b3c13682af16ca090411e8c4f152630fc2fe85191e16141c90042af8506079456e8ecb1da207e415742cf8506079456e8ecb1da207e4273875110c20abe1d88c4e8507079456e8ecb16022c2c1d18b0484db2c344dd8c50848706cc47a4239842212e47224233a016397478242278d7a38dc39241d3845a27aa0e6c9d90a5a27520d5c84b0a5a211a0d4c4f11171063e0648c3882df402402286f48283226c11680c705e6090c0a081c3004a059e0e989c4829f24bc8de824a829b05fc0a68043029e3fe424f414f94aa3f2a0a6c0e700f2043676583788217345c66c902f1a35041e68b84ef1a09035e26e84d71a4d0356602839117f502ce0b8837881531ab43a3810a812313a470b407388823f82029c443143901260c791b7101100a63ae87470eb2134c2b586a50a06161a006c60d0c2221ca005c00d0016165444c400b801a15c42bb88b309d2424c85b81af001622642c9802901560abc7c082d2805322642c984e9212642dc02381af21f603ac54f8af10af5002e006800b0b262262005c053005200342ba88b300163b2c0f284e9212642dc2d083ff00e603341898b2f18c236ac230804880e713a485b81af02ce15ea029c8b31f0100a61208ebb113208f4120800d0aea22cc0058ecb03ca13a484990b707fe164c3028029019a28845978c611b6636ac651846b1b4500a612084e9216e06bc234857a801b22cc0058ecb03ca13a484990b7035e014c09b85a50b3e0ffc16785cd143600a40398241047a181411b800c80e700a427480530b3e3b2c16785a507fe04dc459800b03ca424c85b8fab019a0c4c597912b17521814230908a805313a402980290b3d014e5298898809303e40278056801b1f4c545912a8017011c00688531132002c11981af008e13a411a80730bde08b411d84c1047200940248ecb0dca014c006809103ca424c85b83ff083e280405480b31f6a1fe414182d2816725744a740a99616158c01583ae811b2e2406a8d1880e7002c11981af008e13a411a84cd212608ec006805306ee0dac0128145087a01cc31882f1142e19641694073863e13d41759133020d014e005803184763aea006c00b0476186c048800b0476118402984e9212642dc7658031001a04dc0b681e500e602340698d1f1a46101c302408d825a1f3a039cb6d17a22f5402780f9080e015e015812d0f5d0036230816d03ca00345d48cf318c236cc0868db6801b00345ed8d2b01a63aec3dd400d801a1f9c69180d317a900c6048800b047605b402984e921262cbc5a88abd00622d3409b800d16ad00c6274909301222b04018800b04762cbc5a980f9080e015c5488b5680af13a48498b0b001608ec597822d05b63b2c0d78057059e17343fb82fd0b26286a02bcec90b3e2c5c2b483010fd61f9a029c8811d961b9404884e92126226421180eb21f6002c11d8047035e014c317816f1d922902029d0b709d2424c76580910dca03ac0d7857b0b9a3b32005c0911d9613a484990b7035e0924182830b001601e4075857b005322642e684251d99002e04890b7008e13a44f5909301660244124830b06120c1485b804709d227ac16d8ecb03ca424c158800b146a28cc57c8b0b15de20fc56084f1044e1afc35a81cd00a6015c01480d7168d00a63f288071022053c0a6905f2261002e048824906163b2c0f290b7008e00ac0398b751882326c069808d19721014014812d197e002c0a98853197502360698ecb03ca04dc0148cbe80e70244124830b06120c1417b90b7008e13a44f58ecb03ca0ac40398b89189e023468f81371a5601c6027870b0b8201c2046d0b7189e013c04681ab00563b2c0f2834501f2198a039cecb03ca13a402381a916da034c0548073009a012c1368c8701a6296452d802b0ac2320c202812d104e155400581930ed2053482f426d826e32442e0812d0a26320a054c3450f1e321c0a9843d191501ce04681ab00e619f4339870a80e700ac054815319163cbc643866700e506a6027858481672d4c6938c8d197a2f5c069824f100502462749093216e3b2c0238241047a27ac05985e316a6349c6468cbd0056013c0d485f3144209b46fa87f70686024485682c9095e1b0c741913b0cd917ce85b8c8d1a4e08f465e824f048236cc274909316a63b2c02386e510a6383c0aa812d10b9))) (q (q (ReplayFast.packedGroup 6 0xc142de400d83ae00340f2802900360bac0e3401b801a07940eb8063003600a4187865b10e60c1476084650f520cc48f44029801a075c0f28e2900c6196c14d805b1d6600a41258a2106e900a60eb81e51c52016c85d401b83ca00340eb83bd03b9003632d800d03420cec1ce82cb06c2079402d81d71c520c74140801b047e0dd401483af1ff2022404e81ff15ae25bc1cd8ace813b07047d1408983fa082c0c740298b9e44147928526801b079402d802903ca196c1b0839d05960fd40d28f811d760274714802100b60dd4006829f14fe07840c6808902de004c00e813b09ee0b9c13884810291003625a84bf12ba1094006409d83ba0d140ed88c7097e0ba404e815b11f90fd60f284c31cea07740eb439d86c2079402d90ee871f15b46dd436183ca3b2c02d81d706c20e3c4788f16871f3b2c02d87b5127e0fc478b43619d96016c4684281871e0a040ed431f8bb20c7a185ccff107633da0fcc4d3040a115a038c1f900e10bf62e08037148a3d6c35684ad0e8e3fea006c00d0d390af62be81d6854b0c5c58d428f825a126a046c58101190a2e11687f6836b168c2d982cd106d04062bb830b051e005c0b8857706160a3c00f861502020a2c309860f036a0d8483b82fd0b460af415284e707ea270c4d989af07390d862bb830b051e007c30a810106f2021c1b090f707390fd61b083db810e0de21d9c6150c2612721d8c6011afd0d8618585770f7246821adc501004214f21acc171002e40f214ac24d0f4e283200cc01905290d4600c8f66863f0064350431980321a7a0bcc01902f10c0600c866e85fb184c30782f4840f088c10e836b112904de09b8cf9074e33ea09bc3a316210416782806481ff106c20c40e784262ff203dcbc90aa22f2a00cc13700f6125c0738039082a041407f8019040e28c4528812d0086432c0eb844b14ae1cdc0279036840f03fc08280e7082a125c5188a7114ce04b4103844b0e6e1a5433d81f380021c2a07fc10501ce105401c815f01fe1bdc096812f145a07cc512853f145507ce09b807b0086432c11e8a27145628a41138a34820b01ec00c89e313ee07bc07f812f13d103fe07384150072125c844815e8033039c20a801913ed039e07389c113f604dc03d84e5008a0dc44fc871d1e0e272a00cc53f0031039e07382fd082a03fc0828a3081cf0bf403d8499092e1054082830114a207bc538812f089607cc073430185fa105408284e31f3e039c37b812f0cca29c41b08a0914ad0bf64fd8137008a01ec17e891113950bf6202920d0e461c147ff89f685d708ec3b64177894218cc0bb413793b604dc1d889ce82ef18c4175413793f60bf409b89db13ea054c03d8499092a0c040bb88ea8603276c4fa815300f6125424b832f02ee23da09bc07b084a214c00b804113f21c744e588050f2a04da17ec9db05fa27d418089f90e3a272c1c189cd073e273a180c78d00f50bf623890e083e7129c1ac872c82bf13541a8410589ea3c4a07fc497025a0c6425740e78932125c225872d0e66199437e835a80f7271c20b83b313b6273c4e3807b13960f6c39487210d621dbc73389210482141a03dc07b13f607cc1d989db13ee107c4e38499092e039c4f384bb0e35039e20f8e2f065e0fdc77c83f508c603fc0d1831e80f7271c03d91e113c501ee0f983b313b6273c4e3807b13f200bc07384091395039e4fc80e7072e2734074c45f0991039e26c814b0f3d01ee1d989db035e07cc4e389cf0806272c03d814b02be05640b182fd124217f439e89ed020a18b41cb89cc80f706bc1cb89cd01321b2c07380e900b60c0403d440387b61c843b78e67048224820f9c9cf13ea07cc1d689fa83e727d428189cf138e17ec1d989db03e6226428941f386a627dc0f983710e3e27020f9c9f913ee17ec24a849706ee1704201844913c61cc4399872f035e1cfc3a9877108fe14c482687850736052c4f8856903ca2734510823d03e6447a289c9f713c61c7c20189c106e227e2201c5c1092e081422487330e5e1d4c3b887848767273c20183b313e9100e4e389cf08060ec44fd44038806272c1c1839f1399100e24b83b113f6100c1ed87230e5e194c4f1871d089227e42e288fb13d1141e83c89e286c3126424b83608a07103c4e3435b9e1e0d6a26fc4df21d238ac37c84ad0e9d13d67388ffe8983138425144b989a2075c81144af8932125c905448783fa06f21fac3f51df2121482b4469964a2c841d58ab688b730545ad83ab18311166028845a87ef0fdc1fa443d930a25ec17d89a0848f066472c40dba04e091a040c99301b6093404043d787ae1162092ce1706e902fe09281d68103020402d8eac81672d4405f8b0680f3021c03c40819eee477443f89650a02258c0f28081079a02ca040c87f08d2259416185010102258a059c445087902060408e2719b102060438081016601e2234c469128511ae3228fa488d311a40438e9e88d325442ed90d688c3021c756443d887a0cbc48f8f7712b510f64938f7712c1107687a802d1265101e80488d887c3402428f4149a0120522044d00901110ebe80485f0871f402453d436ba012172a1a2d00915050d0e80491f8863f402486d4301a0123e5a17ed0091cbd0bd68048640831b40240c642eb9f0a0f8c8ad40e1833209cc29a80bb01c2255a0f9ca0d1e49005600a801f03e5) (ReplayFast.packedGroup 6 0xdc401e813b012e021c05a413b810e016c8de808b027607946b98caf1bae085428c805707aa31da09dc4d700b607942a7813b042a06ec17786a718e2340c1138cac8277153c02d81e505de35b209cc13903fe389c1c882ef1add04e61c88cd882231354198410b8332065444f41078b7e3d6a01ac415082e3752019c035007600cc5d64035806a3082080c7b90c0d036e2d98a1881530ffc0b88b5c81133e541aa406d80da23ec04480871f2a053a036c08900da174c21291ac80db0dc40548089010e036c0368561086e05e206dc087015215842ab88bd107a04bc6aa40a98112226c1b88f8f01b623ec08085610aae042c1e481070d2e3344054812f1179042e0448371113601041a980db11f6040410981850312042c2e98ed700ea1e942118593051a0982085c08901b623ec085842313fd042e06d88fb02fe0cd4044808706e215847c7828114be203c5b7410181b6010404483531c89036e020889b01120dc4080810702fe021c02d807f029e04e40b481650912036c882898d0785041e1e2851d0791040644d804101120dc41a981011f1e021c7538561129e016c0308cf119e62fd467381e5122d04064268a1507ce29ca054ccd10b8e33c2044c0a9008205c404440a98152155c2b080c48153254c1b88ea705a6155c2b08eeb03b6045a044ca5f06fd01d688c84fe80e702a4522406d9aaa171c6d240618222015c765810b1a36044403084231a2603e41ff8d1717fa135c03682031fb901b602b812d0401018602b805b00ae157c0308d150822241a030cd17160a04b42af806117fa135c0858d1b022213941838e1719d62e0403a8f4502a201b2030cbfd00ae345c0858d1b022213945308cc701ee018462481b101120404582855f00e604b487a8a81080a107435386af1a26341435e80f30cf2385c2ba84fd223e38a4385807717021334126829100120134025819102a21454114827b04fa178409d4101998e02240858d1b1faa0442044c05707fe016c039cbfd1a2e2c142af88e480c3345c01b81ed037e1abc33c806105722c12030c05b00af345c08881e500c231240448bfd043a00dc1b88d0500ae331c0df879b0d4e1994731844500e5015e02b81110216346c272806101122ff401b8c491a2e3e1c2df91b48113015c44c811080c3015c0858d1b022213940808211042633640448577036a47dc03085a28203015c0f28d170216346c08884e517fa00dc26b8107160a04040968ceb037e1abc33c870b00ee01b470b840c820f00dc0f28d1702220dc410a810719b2171c7ad410197fa015c0f28d170216346c08884e5160a04b40738cc71fc210442028d15074a344a073c5770202169202bc18701ce2c140858d1b0222108c68980f9084a34541ff81e518920874027805702aa073c0a9418781ce2c14096810b1a3604442118d1301f20ffc0f28d17030e42dc5fe84d71fb9061e07381110216346c2128d1519b2088c04491ad0689039e0858d1b0222108c68980f907fe079468b808706e2008404d80e7042a135c0fc8cd88137042c68d81110846344c682843301f2109468a83ff1a2e13946248b550f3a0d242bb87090cca0a44335874d07be0f74254845308aa41b468485bf131a026c0c382551fd60ecc77741f9825e3f72088c37919f200e4282810b1a36345c26a811109ce424c66c8331217a3122088c11117fa33e428283791412075c2b2410b83f2095c68b85c100b6042c5fe811709c2105c0f282cd148a1ab425187471a263f443d641f9960a042c5fe8d17039304b420b81f88217160c0e48ecb02162c1412b82111a2e01c462442578b060f6466c410b91f6042a0e4c41719f200e41bc803f1a2e17040af838f0df2331c33481c9047231240eb891c8407079402d855e8223080c08841cf848233aa0e4ccd90b06197a0a1c5c309bd04465fe895f19f1022666380f703ca2c14095808917fa044467c84e30a0a3f72088cb0501122ff401581e502221abc0dc411180560ac40f2867920763e346824089960a04ac66380f703ca345c04485c7058e1b6436d80f30ea6244c13e408983923124044804709d2345c582812b0056331c07b829111320ffc088868f0ce62464682900b039231240158cc701ee04ac1ff81110d1e19cc48c8d0509fa1cbc2e3901d089e346c21884251e0a1e4c726825702862632044cd17198e03dc0448cf88393345c15881c904360884663829303ca0d8409785c7058e1b6436e8e370d2600040e743618426312410b8cd9198e345c0f282930a0a04bc2e38371058e341428b86d88217174c08540619dae15dc1d9893d00c10d160858ec90f720ecc32a8ceb02aa1f0a19dc12f0add0cc62b983b702bd0c768e0888685d718ac2998a63031503ae50580ea85d33304671838f19a50b9e19e894e85cb026413f429f8bca435c13980c4853733a4672839719e50a06212849e84e30cf44ba4177890205da0a9c1531701080602d8b0483c3223c52189a509f216cc88c889083b71b444474075806e40fc03a41c78756080208fc29d023d06964ce8441134906861b68e0e831f122c43a418d808a1b4a0bcc61f02df1f6445583cf0fbd056e21b894e82931ffc16c413b826605e437082e4813b21e42968874811313543de406384da0482014c51b07a9006e7fc85f4801b079402d800d11e20b2c1f8841321de)) (q (ReplayFast.packedGroup 6 0x260426e8e0280a30d3c01380d100a2013c11c8ddf223e320a107cc051a560bf4693420980f23b2a101c2571f45072e8dc8bf6835f04b4585415b8aae242208dc07b00c1039602f806906ed034e354866920da0dc46b740318cca4432013c0052146080a002c56100c2083c0188dc3000a2eb40138dc309a23712013c02703ca093403080e5184206bc6b0811b0476371465384b30396034c63282131669046e6b080611b220c9c4c589970a66448a072c1e5049a42748fd86ab0d520c94366866904ee4424286851101a6319427685bf166a074485880e51ac10016018824d1b8601846e2820f02b6009c0f2811b047a3084104821518ca13c425c874d0eae38dc3588005037d082608d823f1b2208f46108031045a370c030820f004e07946e284d1049a2cd401681c120261aa4334850d064a079425582290b39046e6e180610062083c013815b1b8a134412681af02360912013c37300c2009c484820b166906be10b8211166a1acc632415b80c200c41078d6102b6090411e8d910f02136a0adc0611b8635841048031041e24241268c2113fa1aac35486cd0cd209d48aa89590a21046e556823f194e30846e184d103ca018463282270d4e06ea018c15b0062046c1b9853b035e085419e41af82360c94030820f1b8a07946e18c65035e329c75d8547047e3a42018c061041e371408d81e51b86056c192833d042231940d78031194d06be82882270d91056e03083db0fed046e1b98061223e075c107890881370f3c4bf40638ac23a9c27490930236174c44c8063008e06bc1b7805b010e0dc404d82f102b627ca176c2ed22010bc64d9843f02f1026e0eb85d310de026c181880f1b0a35bc6c08d8307da190a031c11b09d2424c2b08063028e174c08b886f1f32154c4ce8447111d051e2e989f280c713a4849811b0ba627cc274909302360dbc11d8561047a011c0d782f10b12018c292809f131a051c58d848110610bc62e9811710de3e642a98ea72201046e08d889882f73b2408c8fea8237109475391ad093a127c7ca8a530c6205ec764811b15520bc218ac31507560ea46c34315973e0e9c5cd411b8626046a181c5d312ea208c2e9886f101d099620a84171b8d066e132850103350c060c6824a85df06d432a90cc852f0a5c12d42df91a6217c15a88ce850f1f743f04255a19a095414342998886111c4284287887225d2129c45f0842007c1c241a9851a0d2c190413f9c4a2d1a098cb3b13462a7208dc0cd00d9038e14383ca811f43443bc40198c9a09cc00c82b501c61bbc8f2811b03320c5405c831905be023a071c0b90c9a09cc1e986870d8e1d2c1af82531256157429581a8811f006407186890ed6023a071c3d302620d7a047c315033202e408d80e30602023c13986c504a60f4c326806f12561574295870309e21d3c35f40e38c9a09cc1e986830dd21d8c7a491e51256197405383031dc100661e980b90c9a01bc29b819904e6255c4a68251048e038c09f86ed0dd214ac36a86c504a613c40d4850f05321d3400c87be84df0bbc73e826e861710542088cfa860f139c3a842ef8f42150c185427b84f63cd2176c3d313690b961208eba854b016c10b833c845f208c11782a4806b0b9461e836f19220bb46ea80350072016c10b8d8d02223852176c2e5187a23ec7cc85d31b1a381c0978561117a46ec69542e585da38541b88de309de381c01b82e485db38546ea80350a7e34aa172d0c11a550b3e26e8ac8858f021c43142bd825e1fca11cc12d231105c629b8798804716e4500802307ca05c2009c23900262a120ecc47d03b10ae616685ec852704cc18f40578322029c02b428d908a22a46d1838d1b2d0a06395891e84fb230c146828108fa11d413e8936851b0a0423d88c508fa24b213ec8c3050211c423e887908a609f4141c445235a045a140c47109d509f649b81771269009658a858d0082017c012427ba25a0d5a130c1e50579095e73b820b03fe2b5a114c98b05f625f2100ccfd1a02311c3e58cc483db12342ea40e1879a03820b3c01302cd076e2da84c4839f108c1ac41c1805a121a0dac3b3219906ce0cb82828047008c1e0413d9f2204f42bf82ec83633c9422e4189808a269a0c3c02b0ff9060e0d7840682e32454305416583fa11620a9c1b307c1054629684790277189c5f2413988fa14b43138e928193288c79640599546224a02bc52d08d500a6014803b810e1b2a014c05b0076021c01481e50192257c6e84029a37a0dc404b808b03ca015c10a802880af07046c5402980ae03246f08df5197a00a464640578382349a01dc05b0076015c01d8087237a025c02c84d700b6079409c821502a22a5c09d874d0eae089c3589063194d05468628dc4827715448848a968273016413f403b810e46f402c805b02720b940f28215027600ec1d1818309e22a6209dc151072204ec63641518276318a09cca3b00b301640a8839106e2135c02d81e50272085402b8c73202e12e209cc371027105461b8808700b2135c02d81e502a235c42778ce11b06001e0c1904b0776001a0a8d1bd012e022c26b805b03ca08540a88d19189e341c42081ba82a305446ef8c75027713c409d415189de0544014813b196d0546641813b806e060a02cc05b03ca04ec1b88087237a025c6ed8d79196608546878c7b00b2093c01b82ce8277) (ReplayFast.packedGroup 6 0xb1c18885a080370f6c00d8ecb010e0ddc00d84e9008e021c04480ed1d6a18d42fa808703463a7400d84e91e5e385c24084c91d7a08cc110401b8c2e006c0d180f1223e013a00dd1dd01de02c449480870e56045c00d8501088e063a058c0b1125247748fa82bb1d6a18cc8b780ea81631ecc05891f501de1404043821f1212389c07b80a3018217d4240855910b503de280899d01de006c04383cd04320a02077c087158503ae04382a9055a048c07e80ea80a7172446080531421015e484890d0fea230c02b8902803f21dc2088415207a478c2ba8d65002e007c2428fcf0a8103a60b0899d01c2423c45240e7844a0a6414387da81cb195c50d40db8482187412080d18bce2682062cb3305d239fc100803903ae03146268d29035a332a062c11102863142057c02d01ca2cbc06d80af15962bfc268821115c207940688b2922121d3411380c481cb158406882bd111d036e057810d159503465948aff0aa62cba062caf3075608f455c40af965202bc59383a3165d02be5978b29074e0eac5958ab91ff22cc401682fd149a2bfa04bc50100420d1a02ec03d00b901a60c9884304f60bfc1cf8490809f021c1bb402d805a01b4057402d9b66013c016821d01a100b659680d103ca03940738097009e307426e802d037a1aac36680db008a15846d280c5113633c4111855702ca036413c8d9b04ee0c9403484fd049a078c0ef82a1129e0da447f40e7809e0912068c56101a2056a072cda507562e9a068c04f183a2934678404f8ac203146d280af00da2cb40278d590256034467840db81b63692027cda51b66013c06dc3a31b29013e06d8ba700863694062806d09d23b2c85b8561165a07946788557047a317c06c8ca1009e093c35b909f101a366c27689c5062e08dc3c985b506cd036e6d983ab1b4903462ab80d90fbd03166d280af00da2cb406280451b660db41d38dad0706214c6d48db509b203441048d5914be0ca2068c0d1015e03146d980451b4a0e9c6d688531b6a0db41c18da90ece3072068c0af00da04b459640c5815e36940e38db2815f36546d283a31b65027e07782b31dae41da019c0c503ca02bc019895f16bd00ce057834f00660de203dcf75030500ce5e480c504262da42788217173200fc0f28061015e0d3c2e38ee70e9a15840198bcb00f6089c04f8b708067031410b8b9904260184019856100f6440489188bd0fde0d347648a64818b01845e480af069e036c1058a7d157500ce5e480d1006617042e38bcd173207bc0968aba80670344057834f16be00cc27180c517320b140de86af0dfe111c7cf40c596be03940f280e7018a2f32073c0e5015e0d3c0198b5f01a216fc5e4824b01ce08540308b69140a07a435791690dfe0ffc0af40e781ca02bc1a78aad043903965af805b155e036e030856100f62422009c21100250346057834f01a22f340978b9906f207bc057834f00662d7c5e48a0903ae0b045b440d181a2160c1bf40d181a2079402d8abb1792082c03040d1818a2d7c068896d15750346057834f00d60de2062ca4f015f2eb401380af179a03145af84e1148a1aa433480d1025a2aec1b88bc90f222ed2068c0af179a03442e08bc881a32f2c0578bcd004e03145af8a450d5e1a4c20b90b301ee2e3435687470e6a13045e28bad07e617ec5e3841f07f210c422640c597962eb40318abb015e2f340628b990b8a13641948bc5025a105c01380d10bf62f1c20f888a818b03145d640d1825a105c2e283f30eea1a4c33c81f2815f009c5d680d100c62aec0968bc901ca2e642e380db2232039c030822101da3f0403d85110eaa02bc39a83ff08a1039e5d680d1008e139472240db81ca036c5cc40e5975a0344062c06315762f2409680c5004e42dc5e5806116d213442a883fc81b72f242e3811681a32d7c5d6824b01b60ffc2118bc501f2034206dcbad09ca039c5c680f701a210142088bc5178e15d484b40d1836e2eb4062802701b62aec5e583e9177a1aa433480d081b7009c096818081a32f240138bad06e22ed408d9040818b200401580631575026e053809a8187064c17c832c813f08f411d8e91173214cc04f80db1fdd02be06286f31fde07443fb407389c201ca055c4e1059d02761168381105501e60e181c503a208ba028c4151359006e04387b3016202ac0288b4700c2267c03c8ad1048208f404e8b2915ea14640578b4100360014098813f09620bcc06685f9168e00e420591950c51006e04380510f6601e4568824116520274030801b1ff20824590833b0fd1006e043805100f22b4444c80af003610aa057c08700a21ecc03c8ad104822ca45a380b1015e001444c8f2f0846044c5a140af810e268c074813e80f3018404381b7229201e43d98051015e030c068891100090346028808700f2030c4d1813f0e56094a061c08716920bf45a24079810e01445a384dd168201e45a480c3004e13040dd40c3a3c22d2203cc1b700c2021c8a4808700a22d045a384dd036e1ecc0588401000a13947fc8b43169603e413e81f900f22c8204ec241015602bc743814d0f110146043805106f101e6043899f22ee02ac0578377043a2ce407284fd153e047c06181e280a3014400d80790ba621bc08b401b80361eca028c46100a20344096834f004e140479f809c81a33b2c6174051869e009c06880511cf6)))) (q (q (ReplayFast.packedGroup 6 0x261408a899d045e193405986f10d3622dc17c81331f7902ce46b80c312f5017e2cd85930226054c4db8599046208d4073853301d203cc0f1805f0fe22a2c05940f38b32166c2c989b702a6044c118823501ce14cc074821b044208f4031839881d307740eb82b3120a3342073c59b0b26044c0a98599047e08ec7d5833d0f6103964e980b081c70b341b1406988ea01a204dc1910135035e2728172803b00740b34035806a2d5a023c04714dd035600680fa819706240f440bf83ee20b2059cce919e60e7c5bc40a981fe23ba03ac07502d5023e4508a6c8117022c75d819a8117022c47c808f011609ac0fe408f8236022e006819b060a045c0478263023e022c049c4450245023e0cd800d022e21ec2228945060a049c16a80be81172b3419e400d8ac2003410c40858b9e248c88285b10209006e2b08102801b1584042800d0596040a006c08b0ac21bcc00687b52356006a045c2d1010b158408180850cb63a540bf911902321c32042ced700b6174c1ba84e5223219642f6858b064608c40ef408184da08dc0ed81c30109019e1998b6680af00240a7401581d2039a004c00902c6057424f4009802a00240f28241047e05940c9805703d209e4022808b0102024c10e8067011e33346028b0b051e083c7fc80a8811f064c0b2823f0482002400a81e904f2022c0408093043a019c0f2808f0166300c5628bfb17e240746038ff907363002059c0d70375023e0f48241047e02cc047827901161a9c35e870305b614640f481e5048200dc03083770a760c4c2fc859d0a9e0db2049c1e9056200a406a8060810307941268081012602ce5fd839100c1024e06b8037037a1a9c35e90eb011f32541c88c968103326c6028d0f01ae00dc89a40679c3e0a2202bc01500120794120805719fe105456f4057848200541588379007600a40e5404d8746018200ac03d061e15840b28009002a06b41bc821514d100f6026803d00ad01360268305016a024c11f806704b2012a033c009042a015e00a8378809b3a9c18940159d4e0594120800904f2012c2d38015047e18f4026826d042a2402026c0450a92431c2e7404b8ac206b2004c04b00b6090411f805700120134465837903ae080c0c981e904f20db4049820b03fe0984148829d1d5e2b1a026cff906f1012e0048561009a012c0f38f71020501362b0830f02050026004805b06f10026004806700ae016c120823f02ca064c13c804510a6024c026808f010201842b0890901ae04b410781eb0a9e3132047c57d223e1db40658909023a0182040cb0d05fa2c22026c05b06ed012e182801a8013090402d8ac5005608fc5f4806700ae028c6018009008a214c603812d00e2407480a8bdd17e23a8c5fc4009958a2fdc20a8bf7180a300c2688519148e11c417b833f0e0219ec37b86bd025a1f1c38580770012012c0268191052608aa033c05700b6090411f8165032602046028ac5011e301c7fc882f03ae2fdc53c91df082a1bdc390839717f610840338386811f0904040805b158a08fc0b2819303ae023c13c8bf70f9a29e45f8408f9806075c049826105220a747578bf08103015c02d8241047e064c04080b304f2232c04990790d4e03cc0eb826105220a7404740b38482016c02b80811cfe1dec49840819ff24004498405780b6090402b8081016607a407180e5040a0db410140e596062c2a071cc05152a3002059c0e3016630141d68bf6816724c4185877a8103015c1208081061609f412f408184fa015c02280a900b609040b281931802348c58384dd051e04b46648a7903d6312a02bc05b048203940e0808103d2038c0d081fd0aa202cc02b81c9186d02060e0842f0b763e04104814901010706072805b048208fc1bc805b01c607a486381a107fe0a640e080b303f9070626b81c10d4e1af471b828b1be632ec14786cf1d4222bc6a4824d05b60a246454299986e0a2e2a881fd8ac22422072c05b048209f410183ad0736259c0f4836d041607fc56740579c2630f45ab81fd04f9006e00d8056803f006c00f40218042039203cc02100f10a1e00d82ec84ab008412a428180360c0213dc01b05cd09e600d8428804700840114025803600840124277803623fa0c6c01b031905e600d817884eb006c14f425780360a2a0b7c01b02dd053e00d814e82db00840b641ab803606aa0f8c01b03e1012600d804881f7006c07d414580420512050c0210141094e0108718849f008421c418b8036062a125c01b107908e600d85088467008421d422f803622ea114c01b0fd9089e00d87ba81cf006c07341a78036069a112c01b0619087e00d85228433006c435420980361fea100c01b14ed07de01085b6823b006c08e40838036020a081c01b020505ae010816a83e7008431641e9803628820efc0210b5906de00d81f6835b006c3fb41a3803626d20c9c01b2009063e00d87d28307006c40741818042284a0b2c01b20ad02d600d80b482c3006c3ef415b8036206a0a6c01b1029050e00d8824827f006c40b41318036204a091c01b1039047e00d87d48237006c3fa411380421332086c01b100503e600d87e281ef006c42540f180362122077c01b103103b600d882081d7006c3f340c180361f82058c01b10b1022600d8854810f006c40f40218042006e79f8ea7003617d2027c54f038d006e8ee801b010e) (q (ReplayFast.packedGroup 6 0x15844a9824b088e05ba019c5610086226405a8025018e07c41464031847a010c12087b90c32059427b402f8ac2267411e82411d7600cc0db402b8ac208f40178031133a06dc01580338eda069a018c561005e090430e823d008602a417080ad02d206b404b81b116c60c9c43283948057158401582410c3a26740db803100f2227444b89d904e603da018c561047a06dc3b6899d038a0904051821103a62d8c12d8237087a02dc0c281690c76056c0168f330f2e11b42a884771b5d00ae44c802b005f447406d402b8ac2090411e8043001605a40d681b116c61742005c56104e900060008031005e2c2a000c03300622c2c000800b216e349c6958071189d00060208031180a080c6938b0b005606fc35786930cf20154695870b00ee00042088d231ff2023202acc0500622c2c0e48d26808300c40d7403399c200c4585802b0066313c0fa850b0ce61aa402081b9180901060188b0b00661f04017403380622c2c01780331a0e00c46708d270b8e010444c82231c5217b408b40418ac201846708d270b8e00c4585812b07fe401c602804101820f4c45e4041808e46b2019cd2700622c2c670812b005620d41069031202a2a243388d2b0cca3f7c2338431039e347a018cd2700660dc468384ef006233840208063180900c602d8d2700660dc468381e512da28246028c4f006e015401881bf228a11045bb405580660dc402d81e51a4e341c4b6820f180a00dc277810709ca3e1c52990cc806325b460280371412313c02d8d2700660dc468381e5199a06fc8a2882900621a9a019ccff082a00ca020c0370b8e3d62019c03900b607940198ce112be30141098c4f0222349a019c05b03ca25b456c402f99fe00cc60284e323be1c043588c0509c600bc0358ef1037900ce67f8415025a2b9c3eb8043004a3e544454029868601ec01091f6804f04cc4df4025813202d2003c007013629f466940078136018c04d8007004a009c01980cb008200a44298314806716241d383911aea3fe42c740298756023a013c09b00b6026c0038391004e00cc1d58b970ac200a42e98ff9235900a61b880290192092a019c007019600cc0f2809b00820dc42b08ea700da022412589e1079e042c7c789690306071c26383ab0e9a2e54332835d0e8a099c02a80dc80db174c42991ac8067153c2a98cde804f0e4460980cb08b5009601380251ae600cc60a8d8109a201cc0dd4033873e00cc4378ff90bad00966c084d1182a009c02080251b0a214c6bf809f037601cc2df806d0bf2035c5178d7c80e7034c6c0406d982a16fc208803709ca36040df90df0d5e34b403981b500d9027e0a581e9076101ce3a0841102aa28bc86f8d7d1a5a23242118870804b360460a80270b8200946bf85fb081e13cc60a4025804e0e0c0398d7c800f026c6c18d8b000e35e460c83711ae213bc67084cf01962e7a003cd8b1b0600940f28c1909ae33847c68d7109de001a012c09b15fa360c1b88d710776009462d83a1049a022c670409b9642026c58e8b25072211a40658b1e81372c941d18b20803f007c2e94097812e039c86b4097813e026c1dc85610902025a04fc13f01ce234c04d83b90ac2262c1e88097013e263c23e852d1c01039e07489851f56026c1dc8561022e025c07980e9130a221c742863101ce38b2079cfed01d3026c1dc8561012e12147d48a4b110d026e4c1856101d20cbc8d68953130e221c04d848108862612074c11713060cbc18e40e787c6470204dc09b14a6435a04dc0f30146262c04b80e701d2263c09f809b12823d3c32e40f39316263c09f8887032a252404d894081d326244c784730a5a191409f83d305ee3df43b287870a6e1b9c0ec88d312820c244aa837b1c99039e0d6809b812e1db44c68e4c812f04fc4c5898913061c5438987110e761d243b1809b012e263c322852d0c4a18842ad897905ee095c1244097827e26244c589830e2a1c5c34587130e761a641be87b911a606440538096813704fc4c4898b13061c5438b868b0e261cec387869906fa0f4c05180e7131e1ee44698191012f11d409a809b02ae255408181ad05ee025a073c52d08e60ed206fc0990681033e05d863e816709040e1890f0169027e2f4809f03da045a04fc88702ee470204bc5eb0b5608b40a08095048a010c05a40218d76007e27585910b2e008400f8615012e1ee42ab8a3c803f16442cb801f06b60a540c087b90906027c42f811f0472223c44480e71119027e30a8ebb0b22165c00f835b030218f43dc80b3019e03ac46d88d5013e0382067c109012d027e158858a803f1854306836b003e193c19b401f8c1a193c30a801f0b2e030a00fc60d0c9e0bd42d887b90b2e077c1b590770c2a025c2c885990906478c00f836b013e21dc44c8280813f0bd41b5809f040e011c1bc401f890611c403585610f1a461400f82df013e037c0d6868d0a8a033c4d740df84020f4c06f86830d0e1ce4377877d11d22212059c5990f72435a04bc0b30b3246ac2c885970f72193c46b815b130a025c17b82f912f6030c0c0835b1322267411789391336039e3e4809a818741dc17a84cb046a077a04bc5992356030c04b822e81871664061899b090646b2061c5610b321ee446b813508a646ac4c2815b133a21b4378869b1f7a16643dc88b6816716648d587b90bd617a446b815b12f6) (ReplayFast.packedGroup 6 0xdbc53482a50095014e0188063007e20cc02d807f04864572018c96d0062018c009803f085a3a0c02d836f038a44dc1df80a0806325b4018836f00c60312018c03112da00fc02d8213038a174c4e882a5008500c64b6803f054a2ccc02d8213038a2744025402d867a012a010c04507a6080200bc00915cd0046018800912a61ee4008832f1f2a014a008c0310022123c13784b70f7200b2008c01112a63dfc3dc8021002e228c07c80591159008601880011efe1ee404584470041022e7bf82c3012d00464a98f7f0f7202c400889e51406016602c80e080633dfc04b87b90062008a044c52d000100562b08014810b158414340838ac209ea03dc561133901de2b0827680e715840d240718ac20baa036c56103c101562b0818a809f158449d404d8ac208ba023c561043d01162b08fee808715840c140418ac2236a01cc56112f900ce2b08946805f15844ca402b8ac203b2013c561111d00962b089a4804715844d840178ac222fa008c561143d003e2b089aa8013000401280090022134400b802317162aac1c983831706003c5be8371030e2ad200bc027004a214c00b800900462e0c2108392804f15840128425001210144ce804f00c100267fc8008802300941b683831a3a2e1c052802b004e018c008402b804a02945c3836d070634743c6801180222c22013cc03004a0db41c18d1d0ca634a2012c02500c20e9c1c880cb1a1500960118b85074e2e02011c3ab00c100862b0899d13de073407080f6801315840a38013000201840118009031a254c7ca87b902de009401380211c3617f469440278ac2092c223899c804b158400080e5109e111c0d54023828e004c004818d008a032c75d89531f2a0cbc1b28f2d1c9a0fdc31a83c70786094c1b88a4905b100862a78000803b0914009c01314a60082009c561048200ac009801d0c5e06b400981c5004208f4021802302ca188c27b85932209008e7d58020803b00740158013038a08f402182410046009403c8026804b1584108821705920a14057812d031d008e120802f0ac200cc00e802b0046090401282e5007214b489191bf01320d040d6403992ea356a012c01d004600840218241008200941518974804b090402180210046007401284810ee500ce00e80230042010c12080390066010417282b6808346fc31b8489004900e60098041042200e2020c561003a00ac011824105ca09a415b80df237d00e600e802b0046010c12080330ac200e48df82eb056d00e62b08099024208941344033848200be75d82d2803b090475d802f0056004c010823d0482012c00e816c806309cc0a1402f8ac200ac0218241016a0b9406680c7035900b62478fab084d00ae00080230042010c0158025091e04da015c061000225cc011c56104823aec011800100260714010823d008601847ca81e9016a0254015849d094a109420f817d005a0bcc7a6863b0466484c4918178805b03341c88ce88057158402180b5004601840318013048218d40599213019a0fec0b7402380463fe411e878b004f15841208ebb0359008e1208ebb0096090411e801300620d3c0e280210086008c20f83ed042207442e98975000e225c09688928047004c010842b0ac208f400e824100621db4031834f038a0ddc011821103a2009c0238975000e3f8c096816f1b01008e11e876d0042010c18b825b2216008c8cc40278ac20d3c10881d1008e25d40038e271b0a03640968160802700bc76583070002004c0268d008027010c0138001060e00ac2fe8013005a00840198099147500ce05a814b0065004e00981d7121900ce1ff8cd30b8a0fcc3ba8693000604ac02d8b00805b0134000402b848200b47658241150e33d401083ff19ca00e426f81d70026197c668402780020c1c01083ff047a0904765875107de12dc16e842d085e3ff401c815f0dee1af40138cf5150e0e3c66140278a5e327415590951a21008611e8043004e008401587b909ce04042d081df0de6162c2b091f70aea1c1c86584bd035900ae01082410ac23aec13a40218ac2090411e8033008200844ce8ebb0002028c0d581cd0a5a1934445802b025e04b455040418ac200cc4ce82411d76009c11e8043014616843dc88990326009431c829b124a08a4445812f025a23b486b40338066226418540338482009c7fc83791d76139c4b6836f0bee215c014911912ea3dd43e280be805703dc05c80bb12861db44f74027913200ac73f8561004e3dfc3dc802b0002028c4ce81ab039a14b41e988b5025a04bc4764027913200cc120823d0056009c0688241047a00ac0198027008600942498ebb04ba0a6a013c0430c3a18640488561004226740518165004a064c27b8639124a0a6c4a1888b06363aec241804911e608a432480b9025e04a41238351004e238a019c8991cfe00ae2b08241005600bc019862f04e900ce120823d005600bc01985611d7609da019c56104ea00c617182110f0100be172801a80571584015800d0a4206b4015800d038a08f43b686590ba6085c04281248057158444c87b9005e08f41208f7f06ca00cc0e2802b04ee05643b680310352099421e40338ac22264045805b01060b6406a80df04fe04ac5a44031827a02747a681d5022500be1208ebb0ac200bc01881ac805f09040178033009500be2b0802f047a01043b681ac8083))) (q (q (ReplayFast.packedGroup 5 0x24116814c800f3a9c0098117023e068c00382d3012e03ac00181430d461bc4373844702b6024c001814302ee39741eb8086800f04b40034013823e045c7ca844702b500360028060800f001c04d400587a6001408b801702b6000c75391ad12a6050c04b8471090203ac0248227010e011c29680130bba01a421a810d001a00842a580e2802f047c023832f0886048a002c3d3000a048c222811e802b3a9c04b4013849a3a9c025800300260f4c044814280273a9c00180150026254c1134013849a3a9c025808901723a9c04b864d000616fc449806f121a0ae44bb82b511ce09440708013065e266200acea7012e000c29b801501722a34799852d014e254c46f4015823e050c0cb852d02e1004e29680191351002600e82488007000c0048a530f72002e753800a800b0cbc023400386f21ee40098ea709d600540c9803b00ae017400f8003000e07943c6808500ce257c00240159d4e1ee4529800b002d000e0a385d30026000c45881168007000c2e98117000e3e6400a85c700a1005650383910b8a171c0ce84111bee0e0c70840038156001c0fd81bb0d5219a435687470d5e1a4c3db801506fe3e6401b80291ba607e4821812f01ea38340018a070aa60e4403d81fd1bee107c03f81f3110500a62e28006802b00542e18e51209d005603585290069001e00a806b000e25c44af401580d6001c00989c91831004e00a81ef0052004c0318b92805300b401485bf002a139c0f790bd04e20d34018402d805216fc009801509ce07bc031803f0aee3f3476481b500fe168c32a824912ea285c24691a4805300a408b801503de3f3403f90bd0026139c031803f003e446476b8707005a09240218feb0cb2030a021c7a5142e03f48ae402d8476005485e81ef2232096c01680130096005a016c4e70fde0bbc3d1817a8053005401f8fcb0026005427381ef007e01fc1098029054a00c44ba91191dae007c32c8389068616947d5802d00be0922018c579049e0a9c12a848d1ee900b65548145062500a6109801503de00a4016834d00e2015411d8296805b010c03c89748053084c00a81ef22323b5c0148ea70cb21b5c032804a805300540f79119042600a411d825b005900a6109801503de4464317804b062e01d432c8028802b0a94029803100c601ac1b7805b12da07142e980590eda01e4040897509f6005202cc0771cfe2ccc03d85a91286275c078807d0a71014e029823b12da0ce2029c23b0062004c01f805b12da01fc2e989f308de002a018c0310476014c031842d00260dbc4b685d3028e045c04780590a9a3db41f5808314c626cc4ba838b1c4501664b6814700b6) (ReplayFast.packedGroup 4 0x1d2437886e7001200e4312800f05ae01ec0138177088a0092004c3090011002e0028003002600bc00589988003001401782730001004e00882fb000a0bdc0048039001709cc044400992a6001405d80090a6a002c070800504e6045c0cc8aa322c6033c30180a31b922232005c00504e6067c0cc848f1dda028c4534009822e159c3238005064a013c02380091d0a123c7a38f2b006602f40074009804e045c223807a800f0b3403640059d4e025c08f802b000e046c15f8013000a000c0a1852d1b05001e00980071d4e025c08f81970056001400181430a5a0024075822708fa3b9409d8017021a002c04385af09021d841008d86801300ac00181430a5a00040018143000e3eac0ad84791d4e025c025810f010e002400bcea7009600ac00181430a5a025c08f81970bba188421a8787040205d455280ee80270ac475380970006050c00980eb22621bac3a48227002e012c00d802b08fa18843048087029a43940e9803d0eed004e0038ea7002e006c7d58012802f001c00b895301d5005e00b815b1d4e025c08f819700560014001814305fe054200bc0071d4e025c08f81970056001400181431f5603ac11381388027001c166813102b60ac47538097023e065c01580050006050c23c852d11ce0434157814d0bbe1942004c2f705f6)) (q (ReplayFast.packedGroup 2 0x10417f8647001200140cc832523ca06cc195801b0096045c00380448013000c4498027000200147a1885e800300044a981171f2a0cbc0028325001209cc0268441004900260008953022e3e54197800d00e500060088009005e14b4000400980160014330800b0c8e00140cc832512a6045c027832b0dd6) (ReplayFast.packedGroup 1 0x15000a0004139800c8003002400080050006008c02082ff000e1bc434d847d1f7a042409a807b001e12040bb82830049001e00180230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24150 : (runProg 6 (evenMask 217) (s24150,get4 s24150 0) p24150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h26 h38 h44 h76 h86 h88 h90 h100 h102 h104 h108 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4783,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,Z5836,Z984,Z984⟩,⟨(R u44 Z2138 44),(R Z7211 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3197,(R (R Z7828 u104 104) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z179,(R Z4963 u76 76),Z179,Z179⟩,⟨Z1273,(R Z6559 u116 116),Z1273,Z1273⟩,⟨(R u112 Z2375 112),(R (R Z7380 u104 104) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3376⟩,⟨⟨(R u65 Z449 65),(R (R Z5222 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6796 u88 88),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2654,(R Z7530 u88 88),Z2654,Z2654⟩,Z3641⟩,⟨⟨(R u79 Z745 79),(R (R Z5531 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,(R (R Z6952 u88 88) u104 104),Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R (R Z7670 u104 104) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4823 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5899 u88 88),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2168,(R Z7250 u104 104),Z2168,Z2168⟩,(R u63 Z3234 63)⟩,⟨⟨Z244,(R Z5010 u76 76),Z244,Z244⟩,⟨Z1376,(R Z6663 u116 116),Z1376,Z1376⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7441 u116 116),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3462⟩,⟨⟨(R u79 Z551 79),Z5289,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6822 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7561 u88 88) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩,⟨⟨(R u79 Z792 79),(R (R Z5571 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1935 38),Z6981,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z3014 u90 90),(R Z7709 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1119 86),(R Z6091 u116 116),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u44 Z2245 44),(R Z7305 u118 118),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z331 79),(R Z5056 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1412,(R Z6729 u118 118),Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R Z7489 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3522⟩,⟨⟨(R u79 Z656 79),(R (R Z5420 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6863 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2841 127),(R Z7614 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3747⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5660,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2016,(R Z7014 u118 118),Z2016,Z2016⟩,⟨(R u44 Z3085 44),(R Z7750 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4910 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,(R (R Z6373 u88 88) u104 104),Z1187,Z1187⟩,⟨Z2327,(R Z7351 u118 118),Z2327,Z2327⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z377,Z5131,Z377,Z377⟩,⟨Z1464,Z6768,Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨Z713,Z5488,Z713,Z713⟩,⟨Z1791,(R Z6914 u116 116),Z1791,Z1791⟩,⟨(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R Z7645 u104 104),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118)⟩,Z3823⟩,⟨⟨Z967,Z5750,Z967,Z967⟩,⟨Z2108,Z7178,Z2108,Z2108⟩,⟨(R u63 Z3137 63),(R (R Z7794 u116 116) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z5841,Z988,Z988⟩,⟨Z2144,Z7219,Z2144,Z2144⟩,⟨Z3201,Z7839,Z3201,Z3201⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4971 u26 26) u76 76) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1282 u90 90),(R Z6595 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2381,(R Z7392 u116 116),Z2381,Z2381⟩,Z3397⟩,⟨⟨(R u10 Z472 10),(R (R Z5232 u26 26) u90 90),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u86 Z1534 86),(R (R Z6803 u88 88) u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2668 u36 36),(R (R Z7539 u88 88) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3647⟩,⟨⟨(R u79 Z751 79),(R (R Z5537 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R (R Z6957 u88 88) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2988 u26 26),Z7684,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z5971,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z7269 u116 116),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z268 u22 22),(R Z5031 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1389,(R Z6695 u118 118),Z1389,Z1389⟩,⟨(R u49 Z2511 49),(R Z7450 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3489⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5295,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1627,(R Z6832 u104 104),Z1627,Z1627⟩,⟨Z2755,(R (R Z7565 u88 88) u116 116),Z2755,Z2755⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5576 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),(R Z6990 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z3025 63),(R Z7720 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4358⟩⟩,⟨⟨⟨Z88,Z4887,Z88,Z88⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6199,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z7313 u88 88) u104 104),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),Z5072,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1425,Z6752,Z1425,Z1425⟩,⟨(R u113 Z2537 113),(R Z7497 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3545⟩,⟨⟨Z669,(R (R Z5429 u26 26) u90 90),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6868 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7628 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3767⟩,⟨⟨Z917,Z5727,Z917,Z917⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7019 u104 104) u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3093,Z7755,Z3093,Z3093⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4918 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R Z6395 u88 88) u118 118),Z1191,Z1191⟩,⟨Z2340,Z7358,Z2340,Z2340⟩,Z3320⟩,⟨⟨Z390,Z5166,Z390,Z390⟩,⟨Z1483,Z6773,Z1483,Z1483⟩,⟨(R u113 Z2577 113),(R Z7514 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3614⟩,⟨⟨(R Z720 u74 74),Z5506,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u100 Z1800 100),(R Z6925 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2912,(R Z7650 u118 118),Z2912,Z2912⟩,Z3830⟩,⟨⟨Z972,Z5818,Z972,Z972⟩,⟨Z2115,(R Z7188 u88 88),Z2115,Z2115⟩,⟨(R u127 Z3153 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4812,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,Z5852,Z998,Z998⟩,⟨(R u44 (R u10 Z2149 10) 44),Z7228,(R u44 (R u10 Z2149 10) 44),(R u44 (R u10 Z2149 10) 44)⟩,⟨Z3215,(R Z7850 u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z6619 u116 116),Z1341,Z1341⟩,⟨(R u112 Z2390 112),(R Z7397 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3417⟩,⟨⟨(R (R u10 Z483 10) u26 26),Z5245,(R (R u10 Z483 10) u26 26),(R (R u10 Z483 10) u26 26)⟩,⟨(R u86 Z1546 86),(R Z6811 u104 104),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2672 u36 36),(R Z7545 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3680⟩,⟨⟨(R u15 Z760 15),(R (R Z5559 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1927 38),Z6970,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2992,(R Z7690 u104 104),Z2992,Z2992⟩,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4852,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u86 Z1053 86),(R Z6019 u116 116),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,(R Z7277 u104 104),Z2189,Z2189⟩,(R u127 Z3248 127)⟩,⟨⟨(R u86 Z287 86),(R Z5039 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1394,(R Z6711 u118 118),Z1394,Z1394⟩,⟨(R u49 Z2522 49),(R Z7465 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3496⟩,⟨⟨(R u44 Z585 44),Z5300,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1644,Z6838,Z1644,Z1644⟩,⟨(R Z2775 u22 22),Z7587,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3727⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5585 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1943 38),(R Z6998 u116 116),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3050 127),Z7729,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4410 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4892,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1153,(R Z6223 u116 116),Z1153,Z1153⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7319 u88 88),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u127 Z3292 127)⟩,⟨⟨Z353,(R (R Z5103 u26 26) u90 90),Z353,Z353⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6757 u104 104),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7501 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u10 Z688 10),Z5457,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1736 u36 36),(R Z6879 u118 118),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2872,Z7633,Z2872,Z2872⟩,Z3795⟩,⟨⟨Z948,Z5732,Z948,Z948⟩,⟨Z2040,(R Z7025 u118 118),Z2040,Z2040⟩,⟨(R Z3119 u116 116),(R (R Z7766 u116 116) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4929 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1201,(R Z6483 u116 116),Z1201,Z1201⟩,⟨Z2348,Z7362,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5175,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1496,Z6778,Z1496,Z1496⟩,⟨(R u49 Z2598 49),(R (R Z7519 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u15 Z728 15),(R (R Z5514 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1848 100),(R Z6939 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2940 113),(R Z7658 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3843⟩,⟨⟨Z976,Z5823,Z976,Z976⟩,⟨Z2122,(R Z7202 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3164 127),(R Z7812 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4818 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1017 u88 88),Z5860,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u10 Z2154 10),(R Z7236 u118 118),(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z227 65),(R Z4989 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R Z6639 u104 104),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7408 u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u15 Z518 15),Z5265,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6817,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3689⟩,⟨⟨(R u15 Z766 15),(R (R Z5565 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),(R Z6975 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3003,Z7696,Z3003,Z3003⟩,Z4038⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4858,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1075,Z6035,Z1075,Z1075⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7290 u116 116) u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z308 15),(R Z5044 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1402,Z6720,Z1402,Z1402⟩,⟨(R u113 Z2527 113),(R Z7477 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3505⟩,⟨⟨(R u79 Z645 79),Z5310,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1655,(R Z6846 u118 118),Z1655,Z1655⟩,⟨(R u63 Z2826 63),Z7604,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5629,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1977,(R Z7009 u104 104),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R Z7741 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4416 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4903,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z6285 u118 118),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2318,(R Z7340 u116 116),Z2318,Z2318⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨Z372,(R (R Z5109 u26 26) u90 90),Z372,Z372⟩,⟨(R (R Z1446 u76 76) u90 90),Z6763,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3581⟩,⟨⟨Z706,Z5463,Z706,Z706⟩,⟨(R Z1786 u36 36),(R Z6903 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2881,(R Z7640 u116 116),Z2881,Z2881⟩,Z3810⟩,⟨⟨Z960,Z5737,Z960,Z960⟩,⟨Z2084,(R Z7035 u116 116),Z2084,Z2084⟩,⟨(R u63 Z3125 63),(R Z7773 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4936 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1208 u22 22),Z6539,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u38 Z2365 38),(R Z7374 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3357⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z5208 u26 26) u90 90),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1503,(R Z6791 u118 118),Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩,⟨⟨(R u15 Z741 15),(R (R Z5521 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6948 u88 88),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2952 113),(R Z7665 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩,⟨⟨Z980,Z5829,Z980,Z980⟩,⟨Z2133,(R Z7206 u88 88),Z2133,Z2133⟩,⟨Z3177,(R Z7817 u118 118),Z3177,Z3177⟩,Z4776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4799 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z5837,Z985,Z985⟩,⟨(R u44 Z2139 44),(R (R Z7212 u88 88) u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3198,(R (R (R Z7830 u104 104) u116 116) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1274,(R Z6563 u118 118),Z1274,Z1274⟩,⟨(R u112 Z2377 112),(R (R Z7381 u104 104) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3392⟩,⟨⟨(R u65 Z450 65),(R (R Z5223 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6798 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2656,(R Z7531 u88 88),Z2656,Z2656⟩,Z3642⟩,⟨⟨(R u79 Z747 79),(R (R Z5534 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R Z6953 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,(R (R Z7671 u104 104) u118 118),Z2965,Z2965⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4824 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5955,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2170,(R Z7254 u116 116),Z2170,Z2170⟩,(R u63 Z3235 63)⟩,⟨⟨Z247,(R Z5011 u76 76),Z247,Z247⟩,⟨Z1381,(R Z6667 u118 118),Z1381,Z1381⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z7442 u118 118),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3464⟩,⟨⟨(R u79 Z555 79),Z5290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3699⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5572 u26 26) u90 90),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u38 Z1936 38),Z6982,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z3015 u90 90),(R Z7710 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z6095 u118 118),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u44 Z2246 44),(R Z7308 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3264⟩,⟨⟨(R u79 Z334 79),(R (R Z5059 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1413,Z6748,Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z7490 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524⟩,⟨⟨(R u79 Z657 79),(R (R Z5424 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6865 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),(R (R Z7615 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u86 Z902 86),Z5691,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7015,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3086,(R (R Z7751 u104 104) u116 116),Z3086,Z3086⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4913 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,(R (R Z6375 u88 88) u104 104),Z1188,Z1188⟩,⟨Z2328,Z7354,Z2328,Z2328⟩,Z3317⟩,⟨⟨Z378,Z5141,Z378,Z378⟩,⟨Z1465,Z6769,Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z7511 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3598⟩,⟨⟨Z717,Z5491,Z717,Z717⟩,⟨(R u100 Z1796 100),(R Z6915 u118 118),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7646,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3826⟩,⟨⟨Z969,Z5751,Z969,Z969⟩,⟨Z2110,(R Z7181 u104 104),Z2110,Z2110⟩,⟨(R u63 Z3140 63),(R Z7796 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4807,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5842,Z989,Z989⟩,⟨(R u10 Z2145 10),(R Z7220 u104 104),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3203,(R (R Z7840 u116 116) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z194,(R (R (R Z4972 u26 26) u76 76) u90 90),Z194,Z194⟩,⟨(R Z1283 u90 90),Z6599,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2384,(R Z7393 u118 118),Z2384,Z2384⟩,Z3399⟩,⟨⟨(R (R u10 Z480 10) u26 26),(R (R Z5233 u26 26) u90 90),(R (R u10 Z480 10) u26 26),(R (R u10 Z480 10) u26 26)⟩,⟨(R u86 Z1535 86),(R (R Z6804 u88 88) u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2669,(R Z7542 u88 88),Z2669,Z2669⟩,Z3649⟩,⟨⟨(R u79 Z754 79),(R (R Z5539 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z6958 u88 88),Z1923,Z1923⟩,⟨(R Z2989 u26 26),(R (R Z7685 u116 116) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4838,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1048 u22 22),(R Z5975 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7270 u118 118),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u86 Z276 86),(R Z5033 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1390,Z6699,Z1390,Z1390⟩,⟨(R u49 Z2514 49),(R Z7451 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3491⟩,⟨⟨(R u10 Z579 10),Z5296,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1629,Z6835,Z1629,Z1629⟩,⟨(R u38 Z2765 38),(R (R Z7566 u88 88) u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5578 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),Z6993,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z3037 63),(R Z7721 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4888,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z6203,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7316 u88 88),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5088 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,Z6753,Z1427,Z1427⟩,⟨(R u113 Z2538 113),(R (R Z7498 u88 88) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3546⟩,⟨⟨Z671,(R (R Z5430 u26 26) u90 90),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6870,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),Z7629,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩,⟨⟨Z939,Z5729,Z939,Z939⟩,⟨(R Z2029 u111 111),(R (R Z7020 u104 104) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3101,Z7758,Z3101,Z3101⟩,Z4698⟩⟩,⟨⟨⟨Z141,(R (R (R Z4923 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨Z1192,(R Z6399 u88 88),Z1192,Z1192⟩,⟨(R Z2344 u111 111),(R Z7359 u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3324⟩,⟨⟨(R Z400 u88 88),Z5167,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1491,Z6775,Z1491,Z1491⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z7515 u88 88) u104 104),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3615⟩,⟨⟨Z721,Z5507,Z721,Z721⟩,⟨(R u100 Z1801 100),(R Z6929 u116 116),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2920 49),Z7651,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩,⟨⟨Z973,Z5820,Z973,Z973⟩,⟨Z2116,Z7192,Z2116,Z2116⟩,⟨(R u127 Z3154 127),(R Z7802 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4813 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z5854,Z999,Z999⟩,⟨(R u44 Z2150 44),Z7230,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3216,(R Z7851 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z6623 u118 118),Z1343,Z1343⟩,⟨(R Z2399 u102 102),(R Z7401 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3418⟩,⟨⟨(R (R u10 Z484 10) u26 26),Z5251,(R (R u10 Z484 10) u26 26),(R (R u10 Z484 10) u26 26)⟩,⟨(R Z1549 u90 90),Z6812,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2673 u36 36),(R (R Z7546 u88 88) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3682⟩,⟨⟨(R u15 Z761 15),(R (R Z5561 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1928 38),Z6972,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2994,Z7693,Z2994,Z2994⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4853,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),(R Z6021 u118 118),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2191 44),(R Z7281 u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u86 Z290 86),(R Z5040 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1399,Z6715,Z1399,Z1399⟩,⟨(R u49 Z2524 49),(R Z7466 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u15 Z621 15),Z5301,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,Z6840,Z1645,Z1645⟩,⟨Z2806,(R Z7590 u104 104),Z2806,Z2806⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5586 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1944 38),(R Z6999 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3051 127),(R (R Z7730 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4413 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4893,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,(R Z6227 u118 118),Z1154,Z1154⟩,⟨Z2295,Z7322,Z2295,Z2295⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z365,(R (R Z5104 u26 26) u90 90),Z365,Z365⟩,⟨(R (R Z1443 u76 76) u90 90),Z6760,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2543 49),(R Z7502 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3574⟩,⟨⟨(R u10 Z689 10),Z5458,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u100 Z1752 100),(R (R Z6881 u116 116) u118 118),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2875,Z7635,Z2875,Z2875⟩,Z3797⟩,⟨⟨Z949,Z5733,Z949,Z949⟩,⟨(R u38 Z2046 38),(R Z7031 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7767 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4932 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1202,Z6495,Z1202,Z1202⟩,⟨(R u38 Z2356 38),(R Z7363 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3352⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5176,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1497,Z6782,Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R (R Z7520 u88 88) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R (R Z5518 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z6943 u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2943 113),(R Z7660 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨Z977,Z5825,Z977,Z977⟩,⟨Z2125,(R Z7203 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3165 127),(R Z7813 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4819 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5861,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u10 Z2155 10),Z7237,(R u10 Z2155 10),(R u10 Z2155 10)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z233 65),(R Z5004 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R (R Z6643 u104 104) u116 116),Z1366,Z1366⟩,⟨(R u112 Z2496 112),(R (R Z7409 u88 88) u118 118),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3456⟩,⟨⟨(R u15 Z519 15),Z5266,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6818,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z7551 u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨(R u79 Z786 79),(R (R Z5567 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z6978,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3005,(R Z7702 u116 116),Z3005,Z3005⟩,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1107 86),Z6063,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7291 u116 116),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z309 15),(R Z5046 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,(R Z6724 u104 104),Z1403,Z1403⟩,⟨(R u113 Z2528 113),(R Z7484 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3512⟩,⟨⟨(R u79 Z646 79),Z5311,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1656 u88 88),(R Z6856 u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2834 127),(R Z7605 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5650,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1978,Z7010,Z1978,Z1978⟩,⟨(R u127 Z3062 127),Z7744,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4418 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4904 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),(R Z6287 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2319,(R Z7341 u118 118),Z2319,Z2319⟩,(R u127 Z3297 127)⟩,⟨⟨Z373,(R (R Z5112 u26 26) u90 90),Z373,Z373⟩,⟨Z1447,Z6764,Z1447,Z1447⟩,⟨(R u49 Z2547 49),(R Z7506 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3585⟩,⟨⟨Z707,Z5481,Z707,Z707⟩,⟨(R Z1787 u36 36),Z6905,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2883,(R Z7641 u118 118),Z2883,Z2883⟩,Z3813⟩,⟨⟨Z964,Z5738,Z964,Z964⟩,⟨Z2104,(R Z7036 u118 118),Z2104,Z2104⟩,⟨(R u63 Z3126 63),(R Z7774 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z173,(R (R (R Z4952 u26 26) u76 76) u90 90),Z173,Z173⟩,⟨(R Z1256 u26 26),(R Z6543 u104 104),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u38 Z2366 38),(R Z7375 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3359⟩,⟨⟨(R u1 Z426 1),Z5211,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,(R Z6793 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R Z7527 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R u79 Z742 79),(R (R Z5525 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6949 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2953 113),Z7666,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨Z981,Z5830,Z981,Z981⟩,⟨Z2134,(R Z7207 u88 88),Z2134,Z2134⟩,⟨Z3194,(R (R Z7820 u104 104) u116 116),Z3194,Z3194⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,Z5838,Z986,Z986⟩,⟨(R u44 (R u10 Z2140 10) 44),(R (R Z7213 u88 88) u118 118),(R u44 (R u10 Z2140 10) 44),(R u44 (R u10 Z2140 10) 44)⟩,⟨Z3199,(R (R Z7831 u104 104) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1277,Z6567,Z1277,Z1277⟩,⟨(R u112 Z2378 112),(R Z7382 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3393⟩,⟨⟨(R u65 Z452 65),(R (R Z5224 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1528 86),(R (R Z6799 u88 88) u104 104),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2660,(R (R Z7532 u88 88) u104 104),Z2660,Z2660⟩,Z3644⟩,⟨⟨(R u79 Z748 79),(R (R Z5535 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z6955 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2977,(R Z7672 u104 104),Z2977,Z2977⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4825 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5963,Z1023,Z1023⟩,⟨Z2179,(R Z7255 u118 118),Z2179,Z2179⟩,(R u63 Z3237 63)⟩,⟨⟨Z249,(R Z5029 u76 76),Z249,Z249⟩,⟨Z1382,Z6671,Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z7445,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,Z3465⟩,⟨⟨(R u79 Z556 79),Z5291,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z6827 u118 118),Z1606,Z1606⟩,⟨(R u113 Z2745 113),(R Z7563 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5574 u26 26) u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u38 Z1937 38),(R Z6985 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z3016 u90 90),(R (R Z7715 u104 104) u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z6099,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u44 Z2252 44),(R Z7309 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z335 79),Z5066,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1414,(R Z6750 u88 88),Z1414,Z1414⟩,⟨(R u113 Z2534 113),(R Z7491 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R (R Z5425 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6866 u104 104) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7617 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩,⟨⟨(R u86 Z903 86),Z5692,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7016 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u44 Z3087 44),(R (R Z7752 u104 104) u118 118),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4915 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,(R Z6387 u88 88),Z1189,Z1189⟩,⟨Z2329,(R Z7355 u104 104),Z2329,Z2329⟩,Z3318⟩,⟨⟨Z379,Z5145,Z379,Z379⟩,⟨Z1471,Z6771,Z1471,Z1471⟩,⟨(R u113 Z2575 113),(R Z7512 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3602⟩,⟨⟨(R Z718 u74 74),Z5492,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u100 Z1797 100),(R Z6918 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z7648,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3827⟩,⟨⟨Z970,Z5752,Z970,Z970⟩,⟨Z2112,(R Z7185 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3151 127),(R Z7797 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4810,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z5850,Z990,Z990⟩,⟨(R u10 Z2146 10),Z7223,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3209,(R Z7841 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R Z6603 u104 104),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 Z2386 112),(R (R Z7395 u116 116) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3412⟩,⟨⟨(R u10 Z481 10),(R (R Z5234 u26 26) u90 90),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u86 Z1540 86),(R Z6805 u88 88),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2670 u36 36),(R (R Z7543 u88 88) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3651⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5540 u26 26) u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u38 Z1925 38),(R Z6964 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2990 u26 26),(R Z7687 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),Z5983,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7275 u104 104) u116 116),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u86 Z281 86),(R Z5035 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1392,(R (R Z6703 u116 116) u118 118),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z7453,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3493⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5297,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1630,(R Z6836 u116 116),Z1630,Z1630⟩,⟨(R u38 Z2767 38),(R Z7571 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3725⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5579 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),(R Z6994 u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3045 127),(R Z7727 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4889,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,(R Z6207 u104 104),Z1129,Z1129⟩,⟨(R (R u44 Z2265 44) u48 48),(R (R Z7317 u88 88) u116 116),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z344 79),Z5097,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1429,Z6754,Z1429,Z1429⟩,⟨(R u113 Z2540 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3547⟩,⟨⟨(R u10 Z676 10),Z5432,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6872 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2855,(R Z7631 u116 116),Z2855,Z2855⟩,Z3793⟩,⟨⟨Z940,Z5730,Z940,Z940⟩,⟨(R u38 Z2033 38),(R Z7021 u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3110,(R Z7764 u118 118),Z3110,Z3110⟩,Z4726⟩⟩,⟨⟨⟨Z146,(R Z4924 u76 76),Z146,Z146⟩,⟨Z1199,(R Z6423 u104 104),Z1199,Z1199⟩,⟨(R Z2345 u111 111),(R Z7360 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3325⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5170,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1494,(R Z6776 u116 116),Z1494,Z1494⟩,⟨Z2594,(R Z7516 u88 88),Z2594,Z2594⟩,Z3616⟩,⟨⟨(R Z722 u74 74),(R (R Z5509 u26 26) u90 90),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1808,(R Z6930 u118 118),Z1808,Z1808⟩,⟨(R u49 Z2921 49),Z7652,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩,⟨⟨Z974,Z5821,Z974,Z974⟩,⟨Z2119,(R Z7195 u104 104),Z2119,Z2119⟩,⟨(R u127 Z3162 127),(R Z7805 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4814 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5855,Z1004,Z1004⟩,⟨(R u44 (R u10 Z2151 10) 44),(R Z7231 u104 104),(R u44 (R u10 Z2151 10) 44),(R u44 (R u10 Z2151 10) 44)⟩,⟨Z3222,(R (R Z7852 u116 116) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z225 65),(R Z4980 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,Z6627,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7403 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨(R (R u10 Z485 10) u26 26),Z5255,(R (R u10 Z485 10) u26 26),(R (R u10 Z485 10) u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6814,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R (R Z7548 u88 88) u104 104),Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u15 Z763 15),(R (R Z5563 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1929 38),Z6973,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2997,(R Z7694 u116 116),Z2997,Z2997⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4856,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R Z6023 u118 118),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2215,(R Z7287 u116 116),Z2215,Z2215⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z295 u102 102),(R Z5041 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1400,(R Z6717 u88 88),Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R (R Z7471 u104 104) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3500⟩,⟨⟨(R u15 Z622 15),Z5302,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),(R Z6841 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2814 63),Z7596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3730⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5605,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1948 38),(R Z7002 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z3056 127),(R Z7731 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4901,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R Z6267 u104 104),Z1167,Z1167⟩,⟨Z2300,Z7331,Z2300,Z2300⟩,(R u127 Z3294 127)⟩,⟨⟨Z366,(R (R Z5107 u26 26) u90 90),Z366,Z366⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6761 u116 116),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),(R Z7503 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u10 Z690 10),Z5461,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1763 u102 102),(R Z6882 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2878,(R Z7636 u104 104),Z2878,Z2878⟩,Z3799⟩,⟨⟨Z950,Z5735,Z950,Z950⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z7032 u118 118),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7768 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4934 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1204 u22 22),(R Z6507 u104 104),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2357 38),(R Z7368 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3353⟩,⟨⟨Z406,Z5177,Z406,Z406⟩,⟨Z1499,(R Z6786 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2632 113),(R Z7521 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u15 Z732 15),(R (R Z5519 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6944 u118 118),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2946 113),Z7663,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩,⟨⟨Z978,Z5826,Z978,Z978⟩,⟨Z2130,(R Z7204 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3166 127),(R (R Z7815 u116 116) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4770 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4820 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5862,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u10 Z2156 10),(R Z7245 u116 116),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z237 65),(R Z5006 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R (R Z6647 u104 104) u118 118),Z1369,Z1369⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R Z7410 u88 88),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,Z3458⟩,⟨⟨(R u15 Z531 15),Z5267,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6819,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z7554 u88 88) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨(R u79 Z787 79),(R (R Z5569 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1933 38),(R Z6979 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3012,(R Z7705 u104 104),Z3012,Z3012⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1108 86),Z6067,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7292 u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z320 15),(R Z5054 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,Z6727,Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R (R Z7486 u116 116) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3517⟩,⟨⟨(R u79 Z647 79),(R (R Z5418 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1657 u88 88),(R Z6860 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),Z7611,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩,⟨⟨(R Z887 u22 22),Z5656,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2001,Z7012,Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z7745 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4906 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R Z6354 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2321,(R Z7346 u104 104),Z2321,Z2321⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z374,(R (R Z5113 u26 26) u90 90),Z374,Z374⟩,⟨Z1452,(R Z6765 u88 88),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z7508 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3586⟩,⟨⟨Z711,Z5486,Z711,Z711⟩,⟨(R Z1788 u36 36),Z6907,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2884,Z7642,Z2884,Z2884⟩,Z3814⟩,⟨⟨Z965,Z5740,Z965,Z965⟩,⟨Z2105,(R Z7174 u88 88),Z2105,Z2105⟩,⟨(R u63 Z3127 63),(R (R Z7779 u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4955 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1259 u26 26),Z6547,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2368 38),(R Z7377 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3373⟩,⟨⟨(R u65 Z446 65),Z5215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R Z6794 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2636 113),(R (R Z7528 u88 88) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3637⟩,⟨⟨(R u79 Z743 79),(R (R Z5529 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),(R Z6950 u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2955 113),(R Z7667 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨Z982,Z5831,Z982,Z982⟩,⟨Z2135,(R (R Z7208 u88 88) u104 104),Z2135,Z2135⟩,⟨Z3195,(R (R Z7821 u104 104) u118 118),Z3195,Z3195⟩,Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z987,Z5840,Z987,Z987⟩,⟨(R u10 Z2143 10),(R Z7214 u88 88),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3200,(R (R Z7832 u104 104) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1280,(R Z6575 u104 104),Z1280,Z1280⟩,⟨Z2380,(R Z7386 u118 118),Z2380,Z2380⟩,Z3395⟩,⟨⟨(R Z455 u74 74),(R (R Z5228 u26 26) u90 90),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1530,(R Z6802 u88 88),Z1530,Z1530⟩,⟨Z2665,(R (R Z7537 u88 88) u118 118),Z2665,Z2665⟩,Z3645⟩,⟨⟨(R u79 Z749 79),(R (R Z5536 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R (R Z6956 u88 88) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2986,(R Z7683 u118 118),Z2986,Z2986⟩,Z3878⟩⟩,⟨⟨⟨Z35,Z4827,Z35,Z35⟩,⟨(R Z1044 u22 22),Z5967,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2183 u108 108),(R Z7265 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u38 Z262 38),(R Z5030 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1388,(R Z6691 u116 116),Z1388,Z1388⟩,⟨(R u49 Z2509 49),(R Z7446 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨(R u79 Z557 79),Z5292,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1617,Z6829,Z1617,Z1617⟩,⟨(R Z2750 u118 118),(R (R (R Z7564 u88 88) u116 116) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5575 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1938 38),(R Z6989 u116 116),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z3017 u90 90),(R (R Z7716 u104 104) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z4314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z6177 u88 88),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u44 Z2258 44),(R Z7310 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z340 79),Z5070,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1418 u26 26),Z6751,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2536 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3540⟩,⟨⟨(R u79 Z660 79),(R (R Z5428 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6867 u104 104) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),Z7622,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩,⟨⟨(R Z914 u90 90),Z5725,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7018 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u44 Z3091 44),(R Z7753 u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4916 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R (R Z6391 u88 88) u116 116),Z1190,Z1190⟩,⟨Z2331,Z7356,Z2331,Z2331⟩,Z3319⟩,⟨⟨Z380,Z5165,Z380,Z380⟩,⟨Z1481,(R Z6772 u104 104),Z1481,Z1481⟩,⟨(R u113 Z2576 113),(R Z7513 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3613⟩,⟨⟨(R Z719 u74 74),Z5496,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u100 Z1799 100),Z6922,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R Z7649 u116 116),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118)⟩,Z3829⟩,⟨⟨Z971,Z5817,Z971,Z971⟩,⟨Z2113,(R Z7186 u118 118),Z2113,Z2113⟩,⟨(R u127 Z3152 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z995,Z5851,Z995,Z995⟩,⟨(R u44 Z2148 44),Z7226,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3210,(R (R Z7849 u116 116) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1286 u90 90),(R Z6618 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u112 Z2387 112),(R Z7396 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3413⟩,⟨⟨(R (R u10 Z482 10) u26 26),Z5236,(R (R u10 Z482 10) u26 26),(R (R u10 Z482 10) u26 26)⟩,⟨(R u86 Z1541 86),Z6810,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2671 u36 36),(R (R Z7544 u88 88) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3672⟩,⟨⟨(R u15 Z759 15),(R (R Z5541 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1926 38),(R Z6969 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2991 u26 26),Z7689,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3979⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4846,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R Z6003 u104 104),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7276 u104 104) u118 118),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u86 Z285 86),(R Z5036 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1393,(R Z6707 u116 116),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z7461 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3495⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z5298,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1631,(R Z6837 u118 118),Z1631,Z1631⟩,⟨(R u38 Z2770 38),Z7577,(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5584 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1942 38),Z6997,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3049 127),(R Z7728 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4390 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4891,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z6219,Z1130,Z1130⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z7318 u88 88) u118 118),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5102 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1438,Z6756,Z1438,Z1438⟩,⟨Z2541,(R Z7500 u88 88),Z2541,Z2541⟩,Z3553⟩,⟨⟨(R u10 Z682 10),Z5440,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1712,(R Z6878 u116 116),Z1712,Z1712⟩,⟨Z2871,(R Z7632 u118 118),Z2871,Z2871⟩,Z3794⟩,⟨⟨Z941,Z5731,Z941,Z941⟩,⟨(R u38 Z2034 38),(R Z7024 u116 116),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7765,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4926 u76 76),Z158,Z158⟩,⟨Z1200,(R Z6467 u104 104),Z1200,Z1200⟩,⟨(R Z2347 u111 111),Z7361,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3327⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5172,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1495,(R Z6777 u118 118),Z1495,Z1495⟩,⟨(R u49 Z2597 49),(R Z7518 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨(R Z723 u74 74),(R (R Z5510 u26 26) u90 90),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1817,Z6936,Z1817,Z1817⟩,⟨(R u49 Z2932 49),(R Z7653 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩,⟨⟨Z975,Z5822,Z975,Z975⟩,⟨Z2121,(R Z7200 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3163 127),(R Z7806 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4815 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1010,Z5856,Z1010,Z1010⟩,⟨(R u44 (R u10 Z2152 10) 44),(R Z7235 u116 116),(R u44 (R u10 Z2152 10) 44),(R u44 (R u10 Z2152 10) 44)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z226 65),(R Z4988 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R Z6631 u104 104),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7404 u88 88) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨Z512,Z5261,Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6816 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩,⟨⟨(R u15 Z764 15),(R (R Z5564 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1930 38),Z6974,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3002,(R Z7695 u118 118),Z3002,Z3002⟩,Z4024⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4857,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1063,Z6027,Z1063,Z1063⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7288 u118 118),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨Z300,(R Z5042 u76 76),Z300,Z300⟩,⟨Z1401,Z6719,Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3501⟩,⟨⟨(R u15 Z634 15),Z5306,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1654 u88 88),(R Z6845 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2815 63),(R Z7598 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3732⟩,⟨⟨Z864,Z5606,Z864,Z864⟩,⟨(R u38 Z1950 38),(R Z7006 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 Z3057 127),(R Z7732 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4415 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4902,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1168,(R Z6283 u116 116),Z1168,Z1168⟩,⟨Z2316,(R Z7336 u104 104),Z2316,Z2316⟩,(R u127 Z3295 127)⟩,⟨⟨Z369,(R (R Z5108 u26 26) u90 90),Z369,Z369⟩,⟨(R Z1445 u76 76),(R Z6762 u118 118),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2545 49),(R Z7504 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3577⟩,⟨⟨Z695,Z5462,Z695,Z695⟩,⟨Z1765,(R Z6883 u118 118),Z1765,Z1765⟩,⟨Z2880,Z7639,Z2880,Z2880⟩,Z3800⟩,⟨⟨Z951,Z5736,Z951,Z951⟩,⟨Z2083,(R (R Z7034 u116 116) u118 118),Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7769 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4935 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1205 u22 22),(R Z6523 u116 116),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2358,(R Z7370 u104 104),Z2358,Z2358⟩,Z3355⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z5178,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1500,(R Z6790 u116 116),Z1500,Z1500⟩,⟨(R u113 Z2633 113),(R Z7523 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u15 Z734 15),(R (R Z5520 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6947 u88 88),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2947 113),(R Z7664 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩,⟨⟨Z979,Z5827,Z979,Z979⟩,⟨Z2131,(R Z7205 u88 88),Z2131,Z2131⟩,⟨Z3175,(R Z7816 u116 116),Z3175,Z3175⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4821 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1020 u116 116),Z5872,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2167,Z7249,Z2167,Z2167⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z239 65),(R Z5009 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,(R Z6651 u104 104),Z1375,Z1375⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z7422,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,Z3460⟩,⟨⟨(R u79 Z550 79),Z5285,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6821,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z7555 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3696⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5570 u26 26) u90 90),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u38 Z1934 38),(R Z6980 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3013 u90 90),Z7708,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1110 86),(R Z6075 u104 104),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2241 u111 111),(R Z7293 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z328 79),(R Z5055 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1411,(R Z6728 u116 116),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R Z7488 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3519⟩,⟨⟨(R u79 Z648 79),(R (R Z5419 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6861 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2840 127),(R Z7612 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R Z888 u26 26),Z5658,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2015,(R Z7013 u116 116),Z2015,Z2015⟩,⟨Z3071,(R Z7746 u118 118),Z3071,Z3071⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R Z6371 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2326,(R Z7350 u116 116),Z2326,Z2326⟩,(R u127 Z3299 127)⟩,⟨⟨Z376,(R (R Z5114 u26 26) u90 90),Z376,Z376⟩,⟨Z1455,Z6767,Z1455,Z1455⟩,⟨(R u49 Z2549 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨Z712,Z5487,Z712,Z712⟩,⟨(R Z1789 u36 36),(R Z6910 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7644,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3817⟩,⟨⟨Z966,Z5741,Z966,Z966⟩,⟨Z2107,Z7176,Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4959 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1260 u26 26),Z6555,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2371 u48 48),(R Z7379 u104 104),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3375⟩,⟨⟨(R u65 Z447 65),Z5219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,(R Z6795 u88 88),Z1516,Z1516⟩,⟨(R Z2645 u116 116),(R (R Z7529 u88 88) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3639⟩,⟨⟨(R u79 Z744 79),(R (R Z5530 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R Z6951 u88 88),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z7669 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩,⟨⟨Z983,Z5835,Z983,Z983⟩,⟨Z2136,(R Z7209 u88 88),Z2136,Z2136⟩,⟨Z3196,(R (R Z7827 u104 104) u116 116),Z3196,Z3196⟩,Z4782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24150 ok24150)
