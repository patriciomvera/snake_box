import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s28077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 891813885987192868) (lf 57349)) (node (lf 1564823) (lf 1008885487811084304) (lf 1564823) (lf 1564823)) (node (lf 1908933) (lf 123151745384494) (lf 1908933) (lf 1908933)) (node (lf 16443662515) (lf 1004418177973239864) (lf 16443662515) (lf 16443662515))) (node (node (lf 92918464454789) (lf 837759151358033948) (lf 1098971775351881770) (lf 92918464454789)) (node (lf 57727112224777) (lf 9150395792063801491480) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771729391762) (lf 9150548944137946316878) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250171) (lf 1098993765584724050) (lf 16846250171) (lf 16846250171))) (node (node (lf 87970662170760) (lf 138551552344110) (lf 8560199085085080240196) (lf 87970662170760)) (node (lf 1089973376418857106) (lf 8265069172313467502620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057741) (lf 76972189777932) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260685) (lf 1044912086343516172) (lf 3260685) (lf 3260685))) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487979) (lf 1008900880973807660) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 122609103093796) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 801722101559345172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 774708755769425936) (lf 945863679390810148) (lf 1597579)) (node (lf 10805813401) (lf 8265069165716397735952) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 1008905279020384308) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434676557187077582389300) (lf 122610311200828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476787339) (lf 107213658374184) (lf 891813885987225656) (lf 11476787339)) (node (lf 90067113590792198824411146) (lf 6346436651858344083484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 105013293342740) (lf 1761367) (lf 1761367)) (node (lf 16980549853) (lf 7231790284410349322248) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161436819) (lf 123158389325878) (lf 8560280150977884684358) (lf 14161436819)) (node (lf 64325255864341) (lf 8264916056523206393896) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553499295900) (lf 1098955282677751820) (lf 138553499295900) (lf 138553499295900)) (node (lf 3408159) (lf 8560117989505461846028) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 702640710331105296) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 981879282806997036) (lf 4094124061) (lf 4094124061)) (node (lf 13282196222757368004648) (lf 105014501015590) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211601) (lf 990873288056471572) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 1134996725959720976) (lf 801731997163995174) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 8264843990133075312664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249052440094493458500) (lf 9150593965840568942644) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7986667575) (lf 1044942878508122180) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720901) (lf 107213926875180) (lf 990893079265935416) (lf 86321394720901)) (node (lf 4094009381) (lf 8043555121041219354652) (lf 4094009381) (lf 4094009381)) (node (lf 2039961) (lf 860278797419986952) (lf 2039961) (lf 2039961)) (node (lf 2056415) (lf 7231952413996934955016) (lf 2056415) (lf 2056415))) (node (node (lf 6641530511650192507012) (lf 1135009371618508858) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152768102548) (lf 8043591156435308150824) (lf 134152768102548) (lf 134152768102548)) (node (lf 17248821469) (lf 882786897200971796) (lf 17248821469) (lf 17248821469)) (node (lf 3244331) (lf 9002893890470824935436) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 8264898028930557345808) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714816837451367415836) (lf 8043708252224643252268) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1958123) (lf 105014769451050) (lf 1958123) (lf 1958123)) (node (lf 3473755) (lf 1044916484390387732) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 963877532842246168) (lf 8560199068592405823526) (lf 11208417415)) (node (lf 1384489) (lf 7895981166252251250712) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 9298167921729048674362) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114409) (lf 990902975072010314) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892722831) (lf 13086670894) (lf 990902974870536252) (lf 13892722831)) (node (lf 368681) (lf 810733699934355484) (lf 368681) (lf 368681)) (node (lf 9224371956933029609626) (lf 1098983321566609416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 666609714691473420) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 1135020368882270286) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 1134999473396219944) (lf 8120639541) (lf 8120639541)) (node (lf 1925315) (lf 1098959680724262932) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 81367887282196) (lf 3359035) (lf 3359035))) (node (node (lf 778273) (lf 79169937850384) (lf 778273) (lf 778273)) (node (lf 1630279) (lf 1135006070465789998) (lf 1630279) (lf 1630279)) (node (lf 1958123) (lf 1004410480989077554) (lf 1958123) (lf 1958123)) (node (lf 3309929) (lf 93462515236900) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 1044936275599491108) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 7600896307069098344464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556637982856) (lf 1008919572671741998) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846315699) (lf 107764957872188) (lf 16846315699) (lf 16846315699))) (node (node (lf 92919001391241) (lf 927831143905607708) (lf 990885382684540970) (lf 92919001391241)) (node (lf 57728185999369) (lf 1008889885857775640) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852499027) (lf 9298167932724164952142) (lf 7852499027) (lf 7852499027)) (node (lf 68727732084797) (lf 1098999268176199772) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1812111379) (lf 981883685752750132) (lf 1044942872669454404) (lf 1812111379)) (node (lf 64325255864371) (lf 9298122869240100470812) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241755165) (lf 891789698409218060) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 7231871351402665394188) (lf 3490065) (lf 3490065))) (node (node (lf 10805780617) (lf 684626311821590544) (lf 10805780617) (lf 10805780617)) (node (lf 67623924949035) (lf 6862999537914772619308) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 122609640030244) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 9002812830075578630164) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 990900775847247908) (lf 1089541)) (node (lf 15100813465) (lf 9150548910053085855760) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173196812426) (lf 9150422829054728552500) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 134155384815676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 963877533915988008) (lf 1098979471933276216) (lf 13624500363)) (node (lf 102815948431499) (lf 756690504405811228) (lf 102815948431499) (lf 102815948431499)) (node (lf 16577650899) (lf 111063492976714) (lf 16577650899) (lf 16577650899)) (node (lf 1056863) (lf 747672307484622856) (lf 1056863) (lf 1056863))) (node (node (lf 29139004497941) (lf 138551552344118) (lf 1044946171204337738) (lf 29139004497941)) (node (lf 64324987297813) (lf 92362600988712) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 122605478903828) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 909804095509331980) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 7895909104260166680592) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 837764093791649836) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257833) (lf 909832139229970470) (lf 15638257833) (lf 15638257833)) (node (lf 3342675) (lf 7748515297854340235284) (lf 3342675) (lf 3342675)))) (node (node (node (lf 882786900221427845) (lf 878294296514854936) (lf 8117396146029278461990) (lf 882786900221427845)) (node (lf 88255274414894044026257412) (lf 6641584554839210524696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028331806795) (lf 136347495530550) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880279) (lf 1098986069003329604) (lf 16577880279) (lf 16577880279))) (node (node (lf 6346382602072256233604) (lf 107213927055404) (lf 8560280143281303289912) (lf 6346382602072256233604)) (node (lf 11611234445) (lf 810733698323693596) (lf 11611234445) (lf 11611234445)) (node (lf 104576584825608357357961242) (lf 882810539452432392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 9002839845076273135624) (lf 1958111) (lf 1958111))) (node (node (lf 810733704834072708) (lf 117660831105100) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512781245968695318) (lf 92364077449256) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942187) (lf 909808494965243924) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 909804095912099852) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682645) (lf 6641602564839673528336) (lf 121506840682645) (lf 121506840682645)) (node (lf 1441222253529727008) (lf 9150548925446248644652) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040943819) (lf 945860936517435434) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 8560280123490093989908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271623) (lf 1116999920173121560) (lf 9002956955159259398182) (lf 13745036271623)) (node (lf 57727112241189) (lf 9297933715856727310360) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513254010252525584) (lf 1135020364117164108) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 9445854497302812360888) (lf 1098989367538212938) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187857) (lf 13086851118) (lf 127550328799292) (lf 1187857)) (node (lf 1369119578441187344) (lf 963856087936057372) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 53332555817037) (lf 666609717040283660) (lf 53332555817037) (lf 53332555817037)) (node (lf 3187075) (lf 8117234002149041668108) (lf 3187075) (lf 3187075))) (node (node (lf 10330320810210796666888) (lf 1117010368419266646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639513) (lf 9298122875837170237480) (lf 8120639513) (lf 8120639513)) (node (lf 8929278100447367282850) (lf 105015306240036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 945837291111481364) (lf 3277117) (lf 3277117))) (node (node (lf 778263) (lf 1116971880478523408) (lf 778263) (lf 778263)) (node (lf 12027736550504384708614) (lf 117653515976750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 1044940128856637490) (lf 16040911055) (lf 16040911055)) (node (lf 3252619) (lf 93463857414180) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 111055640952868) (lf 1335429)) (node (lf 270365) (lf 9297996761853464100880) (lf 270365) (lf 270365)) (node (lf 58829979623499) (lf 1008926169741606958) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121131123) (lf 111057050353724) (lf 8121131123) (lf 8121131123))) (node (node (lf 6198790635083801870468) (lf 1008913529384468508) (lf 97861904072754) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 8265069170114444247064) (lf 128105521160329) (lf 128105521160329)) (node (lf 7852417045) (lf 9150593984532266614870) (lf 7852417045) (lf 7852417045)) (node (lf 114852675792889672658288700) (lf 1099005867393450088) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10134659219) (lf 1116999922052169780) (lf 9002956971651933814852) (lf 10134659219)) (node (lf 29140480991253) (lf 774711497971826728) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890977949) (lf 945860934504169484) (lf 123709890977949) (lf 123709890977949)) (node (lf 3424537) (lf 7231889365801174908940) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 8043465042451602014224) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 8043591158634331406380) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 127556167467044) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 828743700665794580) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 837759150552727568) (lf 115454224498724) (lf 4630585349)) (node (lf 303139) (lf 9298140877041540218896) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 1008905279020564532) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298276040563618513076) (lf 1004413780731969604) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42333143965709) (lf 1008913530189774888) (lf 8117450199120411656248) (lf 42333143965709)) (node (lf 1053936882281627786) (lf 9297915703657241051164) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16711950551) (lf 630578720997998600) (lf 16711950551) (lf 16711950551)) (node (lf 14093889000144529899614) (lf 74772159692808) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 83417800140907063963435012) (lf 927848738104918074) (lf 9003002010946742485066) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 1008898681950552104) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 1004400583371014164) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 1044912086343712780) (lf 3309861) (lf 3309861))) (node (node (lf 51131384569877) (lf 9297861653864642740240) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094074925) (lf 9150422824656682041388) (lf 4094074925) (lf 4094074925)) (node (lf 15638241449) (lf 990896932522786854) (lf 15638241449) (lf 15638241449)) (node (lf 3359063) (lf 891794095449096212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 107212584632344) (lf 1098969576328626214) (lf 4764803079)) (node (lf 56628540203047) (lf 8264898033328603856920) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 1008926169741606966) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077753) (lf 1004418178912763974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 774704907278172292) (lf 981891932693938220) (lf 107757508788284) (lf 774704907278172292)) (node (lf 7449468971) (lf 927827290380156956) (lf 7449468971) (lf 7449468971)) (node (lf 138003542139083) (lf 909801897895477256) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 9002893888271801679880) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691192343) (lf 136352529055820) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 837761894768394280) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 945860935041040404) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 945832893065330700) (lf 3227955) (lf 3227955))) (node (node (lf 8117288054694580748428) (lf 7600833256674315042832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 9150593961442522431532) (lf 680003) (lf 680003)) (node (lf 1925293) (lf 1098983323848310826) (lf 1925293) (lf 1925293)) (node (lf 3490145) (lf 828753594659684388) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098481635332) (lf 878294296783290396) (lf 828755795293700138) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 83567984361496) (lf 31338833174537) (lf 31338833174537)) (node (lf 7718232147) (lf 1135024762163740748) (lf 7718232147) (lf 7718232147)) (node (lf 8255135803) (lf 134155384815696) (lf 8255135803) (lf 8255135803))) (node (node (lf 5435957257) (lf 119857706909742) (lf 1044956066809086012) (lf 5435957257)) (node (lf 102816485367955) (lf 8264979100320919928860) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 765688905285795852) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345582600) (lf 1135026963804553306) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614280857) (lf 9298275998224501112872) (lf 136901614280857) (lf 136901614280857)) (node (lf 7047258149) (lf 12818284580) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 747678906030800916) (lf 3440961) (lf 3440961))) (node (node (lf 1319055) (lf 810727102864588816) (lf 1319055) (lf 1319055)) (node (lf 14430036103) (lf 138546787041326) (lf 14430036103) (lf 14430036103)) (node (lf 1990771) (lf 122607895019576) (lf 1990771) (lf 1990771)) (node (lf 3449251) (lf 828760191729549348) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 734172510832263184) (lf 127550328635428) (lf 1335431)) (node (lf 6509830169) (lf 1116971880478769168) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 1135030259721961518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121131109) (lf 115455096930364) (lf 8121131109) (lf 8121131109))) (node (node (lf 9597722763) (lf 1135014318951071772) (lf 8117477217419641045042) (lf 9597722763)) (node (lf 1044936279962468488) (lf 9298122867041077215256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852302357) (lf 9298167939321234718810) (lf 7852302357) (lf 7852302357)) (node (lf 16980599005) (lf 630578718649188360) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013723795) (lf 113262784528438) (lf 990900775847329862) (lf 12013723795)) (node (lf 33538930286613) (lf 774711499985092648) (lf 33538930286613) (lf 33538930286613)) (node (lf 123160135155868) (lf 1004423672578670604) (lf 123160135155868) (lf 123160135155868)) (node (lf 3391773) (lf 7231952416195958210572) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 6198808649475800924176) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998013082) (lf 837764092583657516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15503777959) (lf 134155384815652) (lf 15503777959) (lf 15503777959)) (node (lf 3440975) (lf 882786895388966932) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483200005) (lf 1008895936393117712) (lf 990907372917112868) (lf 2483200005)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 51132727140421) (lf 9150512901047276126260) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135043461982748852) (lf 1004418178778546244) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 81000834017453136196747268) (lf 107213926809644) (lf 909828285167910968) (lf 81000834017453136196747268)) (node (lf 4094009387) (lf 6862963500321660567580) (lf 4094009387) (lf 4094009387)) (node (lf 16711868569) (lf 1004384089891045384) (lf 16711868569) (lf 16711868569)) (node (lf 2105567) (lf 8117315064743311228936) (lf 2105567) (lf 2105567))) (node (node (lf 86321931657349) (lf 1008908582051905594) (lf 1098999263142838352) (lf 86321931657349)) (node (lf 134152768102578) (lf 6862999535715749363752) (lf 134152768102578) (lf 134152768102578)) (node (lf 12986944728738600452128) (lf 105013293056020) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 882782498147827724) (lf 3227943) (lf 3227943))) (node (node (lf 85837127663781805736280084) (lf 756683905859649552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 981879282807177260) (lf 8389107757) (lf 8389107757)) (node (lf 1908905) (lf 1098983323579875366) (lf 1908905) (lf 1908905)) (node (lf 3539287) (lf 8117477200926966628372) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 89620398833688) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 126455112851618) (lf 774702702415675416) (lf 126455112851618) (lf 126455112851618)) (node (lf 1071978770998018190) (lf 8265069188806141919290) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710125199416) (lf 1099000917913403462) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301739535) (lf 1116999921515298860) (lf 108857020432444) (lf 5301739535)) (node (lf 3154485265) (lf 1116978477548290076) (lf 3154485265) (lf 3154485265)) (node (lf 120410684874907) (lf 990896930509520904) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 9002956938666584981512) (lf 1056889) (lf 1056889))) (node (node (lf 10268893319) (lf 1008919577168183374) (lf 10268893319) (lf 10268893319)) (node (lf 8120639543) (lf 963862685006004264) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 1004423673115541524) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 8117513225325939146764) (lf 3424567) (lf 3424567))) (node (node (lf 990879889489035404) (lf 9150359758868735950864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 837768490630152238) (lf 1728707) (lf 1728707)) (node (lf 16980418733) (lf 105015306321970) (lf 16980418733) (lf 16980418733)) (node (lf 3309923) (lf 91264834125860) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92919001325703) (lf 107212853067804) (lf 909820588183748650) (lf 92919001325703)) (node (lf 2751766537) (lf 1116976278525034520) (lf 2751766537) (lf 2751766537)) (node (lf 133605092909203) (lf 1135030259721961548) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 1044950575089516626) (lf 16980598971) (lf 16980598971))) (node (node (lf 720655664502898824) (lf 123158389325870) (lf 9002902928456405270596) (lf 720655664502898824)) (node (lf 837768498751226002) (lf 981870486714155036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 68725718605853) (lf 801717705861644300) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 891789696731217932) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 1135030264486920288) (lf 10268893321) (lf 10268893321)) (node (lf 136351858458776) (lf 94563100639276) (lf 136351858458776) (lf 136351858458776)) (node (lf 1908965) (lf 122608700391460) (lf 1908965) (lf 1908965)) (node (lf 3178821) (lf 9002758786880050085908) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 837748699420868624) (lf 1269903) (lf 1269903)) (node (lf 13356277897) (lf 1116994970222805038) (lf 13356277897) (lf 13356277897)) (node (lf 7718199347) (lf 1004411580903374904) (lf 7718199347) (lf 7718199347)) (node (lf 3219847) (lf 1044932977064558628) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 909828284765110308) (lf 90117)) (node (lf 1826967) (lf 1116971880478588944) (lf 1826967) (lf 1826967)) (node (lf 1613961) (lf 136347495530542) (lf 1613961) (lf 1613961)) (node (lf 16577880275) (lf 1044940129259290680) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907717) (lf 878304192388087836) (lf 882798990822244394) (lf 9731907717)) (node (lf 3825541129) (lf 927825091356966936) (lf 3825541129) (lf 3825541129)) (node (lf 1089990970752647314) (lf 9298122896727891165262) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 87970662154376) (lf 837768497676632116) (lf 9002920942854914785348) (lf 87970662154376)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 53332555702301) (lf 122604942229516) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293453) (lf 1098955282677268492) (lf 3293453) (lf 3293453))) (node (node (lf 10268876937) (lf 6346364587667236257808) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487963) (lf 1116987273641312300) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 14965932068) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 7231925398996240449556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 878296495001272336) (lf 990899676335603748) (lf 1335443)) (node (lf 10805813393) (lf 9150512881256066826256) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 1116991671687888948) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 127556167467068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 107213658439720) (lf 909828284765143096) (lf 13624270987)) (node (lf 90068884532267570048622626) (lf 756690502392545308) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12618104422856248672278) (lf 105015306608690) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975708) (lf 666607517010395144) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7748434236364146507923) (lf 136350381572150) (lf 9003002008747719229510) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9150359772062875484200) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 1099000914021089292) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 9002839847275296391180) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 6862891436130552741904) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 1008900880973873196) (lf 8389107771) (lf 8389107771)) (node (lf 1621361843598311464) (lf 882810541465698342) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3244369) (lf 1098959680723976212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 1135014318145765392) (lf 828753594928267302) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 9297861658262689251352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12249052440094493409292) (lf 9298167918430513791028) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16712130803) (lf 1044942872669577284) (lf 16712130803) (lf 16712130803))) (node (node (lf 95117487743109) (lf 837764099630121004) (lf 1044936275599687736) (lf 95117487743109)) (node (lf 3020201997) (lf 8264916049926136627228) (lf 3020201997) (lf 3020201997)) (node (lf 136354475983000) (lf 860288693024784392) (lf 136354475983000) (lf 136354475983000)) (node (lf 2023663) (lf 828737103596027912) (lf 2023663) (lf 2023663))) (node (node (lf 702645114753925252) (lf 1135014320964337722) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 8264952085320225423400) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304993) (lf 1004410478975811604) (lf 15101304993) (lf 15101304993)) (node (lf 3326251) (lf 7453376395475658784780) (lf 3326251) (lf 3326251))) (node (node (lf 121506572230805) (lf 9150341744470226436112) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 8265069181109560524844) (lf 1564859) (lf 1564859)) (node (lf 2056427) (lf 882810541734133802) (lf 2056427) (lf 2056427)) (node (lf 3490139) (lf 1098959680724140052) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 981891931351760920) (lf 990883183661285414) (lf 13355901063)) (node (lf 2751782949) (lf 8043555118842196099096) (lf 2751782949) (lf 2751782949)) (node (lf 53331750395921) (lf 963883575726948428) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641238713) (lf 1004423676739420234) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 102265520603182) (lf 1098989367538040892) (lf 13892706443)) (node (lf 3020234769) (lf 8264952078723155656732) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 7231790286609372577804) (lf 17249018081) (lf 17249018081))) (node (node (lf 31337759301653) (lf 981902379597906006) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279119897) (lf 7896134297435675148328) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 882786895388770324) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 927820693310390288) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 102258474139694) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1958119) (lf 945860937054306354) (lf 1958119) (lf 1958119)) (node (lf 3285391) (lf 882798990016725028) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1098979471933243428) (lf 1106053)) (node (lf 1318945) (lf 7896044212248988041232) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1117005965339246638) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 107758515421244) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268844169) (lf 927848736091652124) (lf 828760191998033970) (lf 10268844169)) (node (lf 101716168335497) (lf 1116976278525280280) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241804309) (lf 8265123247394833252438) (lf 6241804309) (lf 6241804309)) (node (lf 68727329235005) (lf 1098999263142862940) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 981891933230809140) (lf 1098986069003206724) (lf 3422724115)) (node (lf 33538661834789) (lf 8265123215508996046876) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369885) (lf 909804096918732812) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 7453232280287582666764) (lf 3293461) (lf 3293461))) (node (node (lf 12416458905) (lf 6862873421732043227152) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281242) (lf 810742496027377708) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6912794663) (lf 120959097602084) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 828743699323617300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 878300893047848976) (lf 111056043720740) (lf 872488965)) (node (lf 15100813457) (lf 9298122862643030704144) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 9297996781644673400884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028021) (lf 891820484734795844) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155085) (lf 981877088682983464) (lf 7453367412465659838520) (lf 1155085)) (node (lf 129205167038635) (lf 8043537106642709839900) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430134423) (lf 115461539487826) (lf 14430134423) (lf 14430134423)) (node (lf 1007735) (lf 765686706262540296) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 102265520750650) (lf 1098989367538090058) (lf 1946361877)) (node (lf 93091568025198314593337364) (lf 837761893560336424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 76971183144972) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 7600896322462261133356) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257833) (lf 105014501179430) (lf 15638257833) (lf 15638257833)) (node (lf 3375445) (lf 8117450179329202356244) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 774708756306296856) (lf 8560118003799113007142) (lf 1105927)) (node (lf 1368103) (lf 756688303906160664) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 1008919572671742006) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 1099000917779185732) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 927836092177694764) (lf 9003002001051137835064) (lf 702640716170477700)) (node (lf 11611226252) (lf 85765531222044) (lf 11611226252) (lf 11611226252)) (node (lf 104576584825608357357895706) (lf 882780300131205128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 74772159889416) (lf 1958079) (lf 1958079))) (node (node (lf 810733705035423876) (lf 119859854393420) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11437512781245968597014) (lf 1008898681950617640) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 7748542315054057996300) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682637) (lf 774698304369164304) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 8265123224305089069100) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 990896932791222314) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 9003001981259928535060) (lf 3408225) (lf 3408225)))) (node (node (node (lf 22541666230281) (lf 1134996726496591896) (lf 8560280133385698639910) (lf 22541666230281)) (node (lf 3825541159) (lf 810731499300438040) (lf 3825541159) (lf 3825541159)) (node (lf 1513262256791076880) (lf 981902372551442508) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2056315) (lf 1099000918181838922) (lf 2056315) (lf 2056315))) (node (node (lf 1140957193) (lf 113260637044782) (lf 134148203872316) (lf 1140957193)) (node (lf 1466419) (lf 1134992876326273052) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 105012755988492) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))) (node (node (lf 10330428900450345598996) (lf 1135024766928781398) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 8265123222106065813544) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 122607492284452) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 990873288056274964) (lf 3350935) (lf 3350935))) (node (node (lf 10551960966120767406094) (lf 1134986279256440848) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 14430101703) (lf 119852807667758) (lf 14430101703) (lf 14430101703)) (node (lf 1958121) (lf 1098983324385181746) (lf 1958121) (lf 1958121)) (node (lf 3375481) (lf 945849385739436068) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 123156241842243) (lf 5369200676) (lf 1597573)) (node (lf 6509830173) (lf 927820693310636048) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060747) (lf 1117012562409111598) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389566579) (lf 122609103093820) (lf 8389566579) (lf 8389566579))) (node (node (lf 1138699) (lf 1116982328255512604) (lf 1098976173398392882) (lf 1138699)) (node (lf 101166412513416) (lf 8043744270026546003992) (lf 101166412513416) (lf 101166412513416)) (node (lf 7852499013) (lf 9298167937122211463254) (lf 7852499013) (lf 7852499013)) (node (lf 14020102025499227422780) (lf 5460866824533992112136) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10403094675) (lf 1135006073083625524) (lf 9003002007648207601732) (lf 10403094675)) (node (lf 64324987412517) (lf 6641602578033813061672) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766813) (lf 945832893937762316) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490073) (lf 7748398199865981878284) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 8264825971336519286800) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 8264952087519248678956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040911015) (lf 127550328922148) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 7748461254658811691028) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 107212048007184) (lf 120952453726244) (lf 1409392645)) (node (lf 319523) (lf 9150593946049359642640) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 1116991671688069172) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135043461982863540) (lf 122608700489796) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 42334217805837) (lf 1134999476013858856) (lf 8560172056890246201400) (lf 42334217805837)) (node (lf 1053944578863022218) (lf 774704900902060060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255833) (lf 1004379691844468744) (lf 15101255833) (lf 15101255833)) (node (lf 2105595) (lf 990866690986508296) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657363) (lf 963877535123947578) (lf 990907372917112912) (lf 86321931657363)) (node (lf 134702322573461) (lf 1116985074618056744) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827023) (lf 860288693830090772) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 1098955282677465100) (lf 3326245) (lf 3326245))) (node (node (lf 51131384569869) (lf 6346436645261274316816) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094074909) (lf 9297996777246626889772) (lf 4094074909) (lf 4094074909)) (node (lf 136904835899561) (lf 990883183862710310) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408215) (lf 7748524305053594992660) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4765048839) (lf 107212584697880) (lf 7453367402570055188518) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 9150341748868272947224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 963872580610654266) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515448) (lf 990900776048754758) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 774704907479523460) (lf 1008900885470511148) (lf 945863679390810172) (lf 774704907479523460)) (node (lf 3154436111) (lf 963856087935991836) (lf 3154436111) (lf 3154436111)) (node (lf 121510733373595) (lf 1004413776705437704) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 891787498379329544) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 138551552344140) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 8264979106917989695528) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876163) (lf 945837291984273428) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 990868890010124300) (lf 3326259) (lf 3326259))) (node (node (lf 990879889489084564) (lf 7895981161854204739600) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1614019) (lf 9298167914032467279916) (lf 1614019) (lf 1614019)) (node (lf 2072805) (lf 1098971775352168490) (lf 2072805) (lf 2072805)) (node (lf 3514795) (lf 91263491948580) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098951421956) (lf 774708756574732316) (lf 8117396148228301717546) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 927825091356901400) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020456222074355730) (lf 1008926169741606988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 990907379560972370) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907356971112272592904) (lf 119859854393390) (lf 1098999263142838332) (lf 82209907356971112272592904)) (node (lf 133603213615283) (lf 9297996768450533867548) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241869853) (lf 860280996711710732) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 828739301008506892) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1135026965952036954) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614182553) (lf 810742494416715820) (lf 136901614182553) (lf 136901614182553)) (node (lf 7852564549) (lf 14965768228) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 7231871355800711905300) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 8264952072126085890064) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 102259682132014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 882810542673657912) (lf 7852679251) (lf 7852679251)) (node (lf 3506553) (lf 97860561813540) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 878287698908119056) (lf 134148203708452) (lf 1597575)) (node (lf 270353) (lf 1134986279256686608) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 1135043453861691438) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121131061) (lf 122609640030268) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403029131) (lf 774711505823563816) (lf 990889780731052082) (lf 10403029131)) (node (lf 127555698237576) (lf 8265123213309972791320) (lf 127555698237576) (lf 127555698237576)) (node (lf 1531287651155066948) (lf 9298276025712291807322) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 17249050869) (lf 7231754255613330292744) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161207443) (lf 117660831105078) (lf 1098987168514834502) (lf 14161207443)) (node (lf 64325524332597) (lf 7600833269868454576168) (lf 64325524332597) (lf 64325524332597)) (node (lf 1135030266232520860) (lf 1044912086343999500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490077) (lf 7453313345080875483148) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 6346382602065745772560) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 94563100704812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266164902) (lf 860280998456541222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457359) (lf 909808493555843092) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 1044956066809085988) (lf 4630814725)) (node (lf 1400995) (lf 702645107840745496) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 810742501865848876) (lf 8117477220718175928376) (lf 86321394720907)) (node (lf 3020251149) (lf 774704902915325980) (lf 3020251149) (lf 3020251149)) (node (lf 2040033) (lf 105012487553032) (lf 2040033) (lf 2040033)) (node (lf 2105535) (lf 8560036922513145774088) (lf 2105535) (lf 2105535))) (node (node (lf 99516339658901) (lf 1008913531397734458) (lf 1099005860212703312) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 810740297004122152) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695200) (lf 81370236289044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309863) (lf 7748515293456293724172) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 6862945479326081286160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 1008900880974053420) (lf 8389107741) (lf 8389107741)) (node (lf 16712016041) (lf 1098969576328912934) (lf 16712016041) (lf 16712016041)) (node (lf 3359067) (lf 9002920916466635718676) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 107212584878104) (lf 9002893904764476096550) (lf 13355786375)) (node (lf 1035920284480454790) (lf 6862963498122637312024) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092016033906830) (lf 8043744288718243676218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130805) (lf 122609103142986) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301985295) (lf 1135001675037114412) (lf 990900775847247932) (lf 5301985295)) (node (lf 385065) (lf 1134992876326207516) (lf 385065) (lf 385065)) (node (lf 9224371956933029675210) (lf 990866691188293640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056865) (lf 8560280116893024223240) (lf 1056865) (lf 1056865))) (node (node (lf 14429642899) (lf 1008919579315667022) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 981877083783921704) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 9003001976861882023948) (lf 3473719) (lf 3473719))) (node (node (lf 270363) (lf 9297933711458680799248) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 98961147199534) (lf 1613893) (lf 1613893)) (node (lf 138554170441900) (lf 122607492366386) (lf 138554170441900) (lf 138554170441900)) (node (lf 3342691) (lf 990883183660941348) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10268778631) (lf 810737553593761820) (lf 93463857561642) (lf 10268778631)) (node (lf 7046766629) (lf 1134990677302951960) (lf 7046766629) (lf 7046766629)) (node (lf 133605361344659) (lf 1135043453861691468) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 1044950569250971730) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 136350381572142) (lf 909834882237677636) (lf 720655664502898824)) (node (lf 1089973376486105250) (lf 1008892084881031196) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510321741) (lf 860288693293219852) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 909804095509135372) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1135043456478969976) (lf 12416393367) (lf 12416393367)) (node (lf 136351858360472) (lf 927836086473179180) (lf 136351858360472) (lf 136351858360472)) (node (lf 16443580645) (lf 108858027065380) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 765693304540315668) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 79169937915920) (lf 1564827) (lf 1564827)) (node (lf 1908935) (lf 1135009369000722478) (lf 1908935) (lf 1908935)) (node (lf 16577896691) (lf 105015709139000) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 1098976173398310948) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 101160438923300) (lf 286725)) (node (lf 1564815) (lf 1134986279256506384) (lf 1564815) (lf 1564815)) (node (lf 15637979273) (lf 138546787221550) (lf 15637979273) (lf 15637979273)) (node (lf 16577880243) (lf 1098983324787834936) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268778629) (lf 89620667269148) (lf 9002893906963499352106) (lf 10268778629)) (node (lf 7046897705) (lf 1116976278525100056) (lf 7046897705) (lf 7046897705)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 1044956066809110620) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 878304193998700596) (lf 945863679390908484) (lf 1204243)) (node (lf 33538930286643) (lf 8265105201110486532124) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057693) (lf 882810539720867852) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 6789149493632830849036) (lf 3326221) (lf 3326221))) (node (node (lf 12416393365) (lf 684626311284719632) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232307) (lf 1135001672419229740) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986815079) (lf 115461539381284) (lf 7986815079) (lf 7986815079)) (node (lf 3211591) (lf 801722102901522452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 89619861717008) (lf 1044942872669356068) (lf 1597587)) (node (lf 15100813469) (lf 9298086833846011674640) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 837768491838160948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905641320629) (lf 134153237332028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476885643) (lf 837761900606865448) (lf 101160438956088) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 756690502929416220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248573974) (lf 12818571324) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056891) (lf 7748299118475156291592) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 136352529055798) (lf 945866977925791818) (lf 1220629)) (node (lf 64325524299813) (lf 9297933724652820332584) (lf 64325524299813) (lf 64325524299813)) (node (lf 794719) (lf 105013292859412) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 882782497342455820) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 702640711807500304) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1116987273641377836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1621361843598295080) (lf 1004410480183771174) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3293521) (lf 7453367392674450538516) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 7231952430489609371686) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 6346436649659320827928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 9298276004821570879540) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1044957722250641476) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 878304193461829676) (lf 1098979471933440056) (lf 95118293082253)) (node (lf 4094009357) (lf 9150359765465805717532) (lf 4094009357) (lf 4094009357)) (node (lf 51133398278219) (lf 1004403881100640264) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 8117396129536604045320) (lf 2023647) (lf 2023647))) (node (node (lf 810733705035423890) (lf 113262784528460) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 30239992635415) (lf 9150395800859894513704) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 891794096455729172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359023) (lf 891789697402585100) (lf 3359023) (lf 3359023))) (node (node (lf 121506572230797) (lf 9297915697060171284496) (lf 121506572230797) (lf 121506572230797)) (node (lf 499769) (lf 9150512896649229615148) (lf 499769) (lf 499769)) (node (lf 1925323) (lf 882798991828877354) (lf 1925323) (lf 1925323)) (node (lf 3539291) (lf 8117513229723985657876) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 1008895936929988632) (lf 1044926379995037734) (lf 13356032135)) (node (lf 31338833174565) (lf 8264916047727113371672) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513262256791076940) (lf 1008919572671742028) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16712114361) (lf 1044946171204460618) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706439) (lf 107214866432046) (lf 115454224498748) (lf 13892706439)) (node (lf 368657) (lf 9150395794262824747036) (lf 368657) (lf 368657)) (node (lf 1810525) (lf 1099000913752653832) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 7305577262904345001996) (lf 2105569) (lf 2105569))) (node (node (lf 31337759285257) (lf 1008923975214694486) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 8265105207707556298792) (lf 3825541145) (lf 3825541145)) (node (lf 1990851) (lf 105014500835364) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 909808493555646484) (lf 3522875) (lf 3522875))) (node (node (lf 778267) (lf 981863889644142608) (lf 778267) (lf 778267)) (node (lf 12027664488512300269574) (lf 5100716078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958095) (lf 990896933328093234) (lf 1958095) (lf 1958095)) (node (lf 3482023) (lf 891806189405683748) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 107756703416356) (lf 1138821)) (node (lf 2214830105) (lf 8264979093723850162192) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 1135020364117164078) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 122608700391484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11342585993) (lf 981874339434151964) (lf 828760193340211250) (lf 11342585993)) (node (lf 128105521160359) (lf 1134990677303197720) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852417093) (lf 9150566962934502342742) (lf 7852417093) (lf 7852417093)) (node (lf 14020102025499227619420) (lf 1099000919389798492) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5570207763) (lf 1008913530995081268) (lf 8117513256112264724548) (lf 5570207763)) (node (lf 33538661834773) (lf 9298140883638609985564) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718491165) (lf 1004413776973873164) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375385) (lf 747674509326467084) (lf 3375385) (lf 3375385))) (node (node (lf 12416393353) (lf 684626313297985552) (lf 12416393353) (lf 12416393353)) (node (lf 11585104750433446215706) (lf 7600869300864496861228) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16577798375) (lf 120952655151140) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 7231952420594004721684) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 89619861782544) (lf 1044946171204288548) (lf 1409359877)) (node (lf 1008894837687255184) (lf 8265123208911926280208) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388921925) (lf 963869282075770932) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641205941) (lf 1004411581708681284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 42332338626571) (lf 981891932425502760) (lf 882806687403638840) (lf 42332338626571)) (node (lf 837764100167843978) (lf 8264898035527627112476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798001593970114710) (lf 120959097626716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007711) (lf 828737101985251336) (lf 1007711) (lf 1007711))) (node (node (lf 3556974613) (lf 107214866579514) (lf 8117513259410799607882) (lf 3556974613)) (node (lf 93091568025198314593222676) (lf 92364077383720) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843423) (lf 860280997248581652) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 945832893065166860) (lf 3227941) (lf 3227941))) (node (node (lf 33537050976269) (lf 8264843985735028801552) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 8043618180232095678508) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712016101) (lf 945860936248999974) (lf 16712016101) (lf 16712016101)) (node (lf 3424597) (lf 8560172037099036901396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543577607) (lf 878296495538143256) (lf 909818389160493094) (lf 1543577607)) (node (lf 30239724216359) (lf 756688305382555672) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 981902372551442486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117028513516142806) (lf 909835982755938374) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 774698310208405636) (lf 927848737165393964) (lf 9003056044246666379320) (lf 774698310208405636)) (node (lf 3154468903) (lf 837755296490569756) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825607806998102042) (lf 1004410478170505224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445859000902036996286) (lf 990866690986704904) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 123156241842252) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1116985074618122280) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 105013293219860) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 8117477196528920117260) (lf 3162419) (lf 3162419))) (node (node (lf 121506572181645) (lf 6862963493724590800912) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 9150566939844758159404) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 990885382885965866) (lf 15772246187) (lf 15772246187)) (node (lf 3440993) (lf 9003056024455457079316) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014318682636312) (lf 801734196187250730) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 83566507966488) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 1008923970718318668) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 122609640030288) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 113262784528430) (lf 990907372917112892) (lf 44531361882121)) (node (lf 32439284441139) (lf 837755297698627612) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 76972189581324) (lf 53332555816989) (lf 53332555816989)) (node (lf 3219847) (lf 9002677717688710758412) (lf 3219847) (lf 3219847))) (node (node (lf 10330428896601853558792) (lf 1008926176385433690) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973658265) (lf 9150593959243499175976) (lf 101716973658265) (lf 101716973658265)) (node (lf 7852597349) (lf 105015708942372) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 1044916484390027284) (lf 3375425) (lf 3375425))) (node (node (lf 1319067) (lf 810727101388193808) (lf 1319067) (lf 1319067)) (node (lf 13893165191) (lf 123151745204270) (lf 13893165191) (lf 13893165191)) (node (lf 2105577) (lf 1098976173398679602) (lf 2105577) (lf 2105577)) (node (lf 3408249) (lf 1044928579017981988) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 734170311808974864) (lf 115454224334884) (lf 1138823)) (node (lf 2214797329) (lf 981863889644388368) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 1135026961187029038) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389599349) (lf 6375997500) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033271307) (lf 1116999920441557020) (lf 882803388868755506) (lf 5033271307)) (node (lf 127555698237606) (lf 8265105198911463276568) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241689621) (lf 9298276023513268551766) (lf 6241689621) (lf 6241689621)) (node (lf 14020088513050675216444) (lf 630578717038575624) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013707411) (lf 102265520603190) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 64324987412501) (lf 774711498508697640) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218653) (lf 990896930777956364) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522841) (lf 9002776796880513089548) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 9150269686876188377104) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 9150395803058917769260) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 8117396136133673811988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 927848735286345744) (lf 127550328799268) (lf 2483134469)) (node (lf 352291) (lf 9298167898639304491024) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 1135006070465986612) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117027414004498612) (lf 945863686705791044) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 80999653353768227677749252) (lf 1135014319756378152) (lf 9002893914660080746552) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 2040023) (lf 860268901815189512) (lf 2040023) (lf 2040023)) (node (lf 2105591) (lf 1044909887320260616) (lf 2105591) (lf 2105591))) (node (node (lf 99516071190675) (lf 981886984287633466) (lf 1098993765584617552) (lf 99516071190675)) (node (lf 134702591025301) (lf 1134999473395974184) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843297) (lf 828743701672427540) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407))) (node (node (lf 85835946946058649289785356) (lf 756683905322778640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107765) (lf 927836086473424940) (lf 8389107765) (lf 8389107765)) (node (lf 2040041) (lf 1004423674323501094) (lf 2040041) (lf 2040041)) (node (lf 3424599) (lf 909808493958610964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 837759151089598488) (lf 882796791798988838) (lf 9597689991)) (node (lf 127004935774343) (lf 774702701878804504) (lf 127004935774343) (lf 127004935774343)) (node (lf 999912930287337614) (lf 1008908577555447866) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872496543863466164280) (lf 1004423676470984774) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 990899676335603772) (lf 1171471)) (node (lf 11142328842320922066958) (lf 981870486713909276) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 138003542139035) (lf 945860934235734024) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 990866690986868744) (lf 1056893) (lf 1056893))) (node (node (lf 5838921751) (lf 963883583041880142) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 9297996775047603634216) (lf 3825655849) (lf 3825655849)) (node (lf 1876131) (lf 1004418175557320724) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 1044912086343876620) (lf 3424565) (lf 3424565))) (node (node (lf 990879889489084556) (lf 8043555114444149587984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 1876141) (lf 860288695843356722) (lf 1876141) (lf 1876141)) (node (lf 3539297) (lf 882796790993436708) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432583) (lf 878296495806578716) (lf 882798990016872490) (lf 84122371432583)) (node (lf 57727112241161) (lf 981868287690653720) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361377491) (lf 1135026961187029068) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 990907373118521426) (lf 16980599019) (lf 16980599019))) (node (node (lf 79724190736521) (lf 123156241842222) (lf 891820483728162884) (lf 79724190736521)) (node (lf 133602810945683) (lf 927827290380402716) (lf 133602810945683) (lf 133602810945683)) (node (lf 68725718605901) (lf 765688908842614796) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 76969840771084) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 1117015863829921888) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 94561624244268) (lf 101716906541208) (lf 101716906541208)) (node (lf 7852564517) (lf 107764957872164) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 747678907372978196) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 9150395787665754980368) (lf 1826977) (lf 1826977)) (node (lf 1630405) (lf 927843783054671918) (lf 1630405) (lf 1630405)) (node (lf 7852679219) (lf 1004410481391730744) (lf 7852679219) (lf 7852679219)) (node (lf 3539321) (lf 882803388063301668) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204363) (lf 756694357259911184) (lf 909834881834975268) (lf 1204363)) (node (lf 6509830161) (lf 7896134284241535614992) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 837768490630168628) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389566565) (lf 120959097602108) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476770955) (lf 878296496611885096) (lf 9003056040948131495986) (lf 11476770955)) (node (lf 1400875) (lf 9298140881439586730008) (lf 1400875) (lf 1400875)) (node (lf 1531274456344330260) (lf 9298276029010826690656) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 141304224719069) (lf 8117197971152999383048) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013756563) (lf 119859854393398) (lf 8117513257211776352326) (lf 12013756563)) (node (lf 31339638464533) (lf 7895981175048344272936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520860) (lf 1044957718492545036) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522845) (lf 828739302619283468) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 702640709794234384) (lf 12550643867) (lf 12550643867)) (node (lf 4094124085) (lf 927836086473244716) (lf 4094124085) (lf 4094124085)) (node (lf 1908841) (lf 860285396503117862) (lf 1908841) (lf 1908841)) (node (lf 3490127) (lf 81369229656084) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9463472261) (lf 1116982327450206224) (lf 1099005860212703268) (lf 9463472261)) (node (lf 1466531) (lf 702645109854011416) (lf 1466531) (lf 1466531)) (node (lf 51132727140365) (lf 9150548929844295155764) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 95117487743115) (lf 878300894926897196) (lf 9002920936257845018680) (lf 95117487743115)) (node (lf 33538124898341) (lf 7600833263271384809500) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843353) (lf 74773166325768) (lf 1843353) (lf 1843353)) (node (lf 2056439) (lf 765686707470549000) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190661) (lf 1116994973108994106) (lf 9003002015344788996178) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 7600869298665473605672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095471648) (lf 122605479100436) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326247) (lf 8117450174931155845132) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663780156267462668) (lf 756683907336044560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 1116987273641558060) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925227) (lf 1099000915765919782) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 945837291111841812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 927848735823216664) (lf 891803991053746214) (lf 11208351879)) (node (lf 1035920284480454790) (lf 774702703892070424) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412365) (lf 8265105217603160948794) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905775554745) (lf 945866978798223434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 1135014320024813612) (lf 111056043720764) (lf 9731956875)) (node (lf 3154452497) (lf 810733698457960476) (lf 3154452497) (lf 3154452497)) (node (lf 8191345281055680184474) (lf 1004423672310235144) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 9003001974662858768392) (lf 2105597) (lf 2105597))) (node (node (lf 14429642887) (lf 1117005970372755534) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 1008898681950797864) (lf 3825639465) (lf 3825639465)) (node (lf 1892515) (lf 1044957719029415956) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 801722100888141844) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 810727101253926928) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 1008905279020367918) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 882810542271004722) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 1044926379994693668) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11342520455) (lf 89620667088924) (lf 990885382684377130) (lf 11342520455)) (node (lf 31338833158153) (lf 810731499434704920) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970954113218) (lf 8043744299713359953998) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 1044957723190165586) (lf 16846315707) (lf 16846315707))) (node (node (lf 79724123619464) (lf 136352529055790) (lf 7748542345840383574084) (lf 79724123619464)) (node (lf 1089970077883973778) (lf 1134992876326453276) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8389402717) (lf 1004403881369075724) (lf 8389402717) (lf 8389402717)) (node (lf 3195149) (lf 76971182948364) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116994424494424216) (lf 963864884029014060) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 2007269) (lf 122608834625572) (lf 2007269) (lf 2007269)) (node (lf 3227973) (lf 7453250299084138692628) (lf 3227973) (lf 3227973))) (node (node (lf 1826971) (lf 927820693310455824) (lf 1826971) (lf 1826971)) (node (lf 1630345) (lf 113254932774958) (lf 1630345) (lf 1630345)) (node (lf 16846332147) (lf 122607895183416) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 101159096746020) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3359103) (lf 990893079265738788) (lf 155659)) (node (lf 1826959) (lf 837748700628860944) (lf 1826959) (lf 1826959)) (node (lf 1908873) (lf 963883575726948398) (lf 1908873) (lf 1908873)) (node (lf 16846315731) (lf 1099000916973879352) (lf 16846315731) (lf 16846315731))) (node (node (lf 11342520453) (lf 107212853313564) (lf 8117477213021594533930) (lf 11342520453)) (node (lf 7046766601) (lf 963853888912982040) (lf 7046766601) (lf 7046766601)) (node (lf 6241804357) (lf 9150593980134220103758) (lf 6241804357) (lf 6241804357)) (node (lf 68727732084829) (lf 1044957723861254236) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1543675923) (lf 98966985867316) (lf 990899676335702084) (lf 1543675923)) (node (lf 31339638579237) (lf 9150548916650155622428) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369933) (lf 882782499154460684) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 747674507984289804) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349897) (lf 6641512492847125954576) (lf 101715631349897) (lf 101715631349897)) (node (lf 67624059232283) (lf 810742494550982700) (lf 67624059232283) (lf 67624059232283)) (node (lf 7047274567) (lf 115455096930340) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 8560090972305744085012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 107212047761424) (lf 1098986069003108388) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 8265105194513416765456) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 8264979113515059462196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664576181) (lf 134148203995196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624369291) (lf 927848736896958504) (lf 1044936275599523896) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 6862945485923151052828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430134471) (lf 107764958093380) (lf 14430134471) (lf 14430134471)) (node (lf 1056887) (lf 9002677715489687502856) (lf 1056887) (lf 1056887))) (node (node (lf 1677893651) (lf 138549404860470) (lf 990902974870585418) (lf 1677893651)) (node (lf 64325524299797) (lf 810740295393460264) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 81370236092436) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 891789696731414540) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 7600761199080276983824) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 1135001672419295276) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908967) (lf 891817740720455718) (lf 1908967) (lf 1908967)) (node (lf 3342673) (lf 882786896194338836) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 878287699444989976) (lf 828753596270444582) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 756688303369289752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523139655) (lf 123151745384502) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 1098986074036666436) (lf 16712130775) (lf 16712130775))) (node (node (lf 95118293049477) (lf 94568939356204) (lf 9002956965054864048184) (lf 95118293049477)) (node (lf 33538124849165) (lf 9297933718055750565916) (lf 33538124849165) (lf 33538124849165)) (node (lf 67626072694859) (lf 105012487749640) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 8560117987306438590472) (lf 2023615) (lf 2023615))) (node (node (lf 810731505810817156) (lf 117658683621452) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512781245968695334) (lf 9297969753449839362088) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 9002902897670079692812) (lf 3457327) (lf 3457327))) (node (node (lf 88521223348365) (lf 774698303832293392) (lf 88521223348365) (lf 88521223348365)) (node (lf 499745) (lf 8265105209906579554348) (lf 499745) (lf 499745)) (node (lf 1925291) (lf 909820589593149482) (lf 1925291) (lf 1925291)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 1116982327987077144) (lf 1098969576328790054) (lf 1122313)) (node (lf 22542605918217) (lf 9150359763266782461976) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292496) (lf 1117005965339246668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712016057) (lf 1044957722653294666) (lf 16712016057) (lf 16712016057))) (node (node (lf 927820697673220230) (lf 10939367470) (lf 120952453726268) (lf 927820697673220230)) (node (lf 335889) (lf 9297969746852769595420) (lf 335889) (lf 335889)) (node (lf 6510321755) (lf 860268902083624972) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 666609716033650700) (lf 3162371) (lf 3162371))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639529) (lf 9150548923247225389096) (lf 8120639529) (lf 8120639529)) (node (lf 1990819) (lf 105014769303588) (lf 1990819) (lf 1990819)) (node (lf 3178813) (lf 81369229459476) (lf 3178813) (lf 3178813))) (node (node (lf 188431) (lf 1008885487811018768) (lf 188431) (lf 188431)) (node (lf 12027736546106338197510) (lf 113254932594734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 1004423675128807474) (lf 16040943823) (lf 16040943823)) (node (lf 3277173) (lf 909820588183601188) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 108856349261860) (lf 1204357)) (node (lf 2214830097) (lf 9150422809263519252496) (lf 2214830097) (lf 2214830097)) (node (lf 58829174317131) (lf 1008923970718318638) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007157) (lf 111063492804668) (lf 2007157) (lf 2007157))) (node (node (lf 11342651529) (lf 981891931620196380) (lf 9002839868166017318962) (lf 11342651529)) (node (lf 128104447402121) (lf 7896134288639582126104) (lf 128104447402121) (lf 128104447402121)) (node (lf 5570600981) (lf 9298140915524447191126) (lf 5570600981) (lf 5570600981)) (node (lf 14020102025499227619388) (lf 1099005860212703327) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570453523) (lf 1116991674574110772) (lf 8560235113882099269700) (lf 5570453523)) (node (lf 64325524299827) (lf 9298167905236374257692) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218715) (lf 122604942393356) (lf 139103322218715) (lf 139103322218715)) (node (lf 3408153) (lf 765688906493804556) (lf 3408153) (lf 3408153))) (node (node (lf 6789122479188201341064) (lf 7600743184681767469072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 7896017206044386557996) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 122610311200804) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 7453313349478921994260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 107212047826960) (lf 1098989367538040868) (lf 2483101701)) (node (lf 1335331) (lf 9150566924451595370512) (lf 1335331) (lf 1335331)) (node (lf 51132727140427) (lf 981883680853688372) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135043461982863588) (lf 909834883244310596) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 24740957921293) (lf 1008898686447255592) (lf 7748515317645549535288) (lf 24740957921293)) (node (lf 1053944578930204834) (lf 9150341751067296202780) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1843415) (lf 134153237332063) (lf 1843415) (lf 1843415)) (node (lf 974943) (lf 74770817515528) (lf 974943) (lf 974943))) (node (node (lf 3557007381) (lf 927843788759089210) (lf 9002956974950468698186) (lf 3557007381)) (node (lf 101716973740181) (lf 927833887449923624) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 860285395295158292) (lf 1827035) (lf 1827035)) (node (lf 3260709) (lf 990868890009960460) (lf 3260709) (lf 3260709))) (node (node (lf 51129237020685) (lf 9150287701274697891856) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 8264979109117012951084) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 1004418176765280294) (lf 1908965) (lf 1908965)) (node (lf 3539285) (lf 9002893894868871446548) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617319431) (lf 89620398587928) (lf 91264834306086) (lf 2617319431)) (node (lf 30239724199943) (lf 8043537104443686584344) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 1008923970718318646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 1004413780866187334) (lf 2039929) (lf 2039929))) (node (node (lf 774704907479523466) (lf 981879287706239020) (lf 909834881834975292) (lf 774704907479523466)) (node (lf 3154468879) (lf 85767007617052) (lf 3154468879) (lf 3154468879)) (node (lf 121510733439179) (lf 1004411577682149384) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 7748515291257270468616) (lf 2105473) (lf 2105473))) (node (node (lf 1677910023) (lf 123158389325900) (lf 1677910023) (lf 1677910023)) (node (lf 3825655861) (lf 1134999473396039720) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 122605479264276) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 9002920912068589207564) (lf 3195187) (lf 3195187))) (node (node (lf 720662262378037388) (lf 774698305845559312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 614467) (lf 9298140892434703007788) (lf 614467) (lf 614467)) (node (lf 2072811) (lf 1044940128319766570) (lf 2072811) (lf 2072811)) (node (lf 3473761) (lf 765703198936973348) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740061023700435124228) (lf 756694358065217564) (lf 828755793951522858) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 837753097467314200) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 1117010363385823308) (lf 6107619411) (lf 6107619411)) (node (lf 8389615675) (lf 122610311200848) (lf 8389615675) (lf 8389615675))) (node (node (lf 5435957261) (lf 117660831105070) (lf 1098993765584617532) (lf 5435957261)) (node (lf 92487031319405306755432466) (lf 7896044218846057807900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869901) (lf 122604942032908) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 747674506507878412) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598984) (lf 1117012567442522202) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136901614280873) (lf 9298167911833444024360) (lf 136901614280873) (lf 136901614280873)) (node (lf 7047258181) (lf 122607894986788) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1098959680723779604) (lf 3408193) (lf 3408193))) (node (node (lf 1319063) (lf 6862999522521609830416) (lf 1319063) (lf 1319063)) (node (lf 15503909063) (lf 136347495350318) (lf 15503909063) (lf 15503909063)) (node (lf 17181819112) (lf 1099000916571226162) (lf 17181819112) (lf 17181819112)) (node (lf 3424633) (lf 1098971775351734308) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 878285499884830736) (lf 120952453562404) (lf 1204359)) (node (lf 270361) (lf 1008885487811264528) (lf 270361) (lf 270361)) (node (lf 99739700883462732043010058) (lf 1117015860944044078) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727597867061) (lf 115461539381308) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 1134996726765027356) (lf 9002893911361545863218) (lf 5033517067)) (node (lf 127554691580040) (lf 9150548914451132366872) (lf 127554691580040) (lf 127554691580040)) (node (lf 7852498965) (lf 9150593986731289870426) (lf 7852498965) (lf 7852498965)) (node (lf 14020102025498824769596) (lf 6789032397843495747592) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14161191059) (lf 13086851126) (lf 909835981749305414) (lf 14161191059)) (node (lf 33538930286629) (lf 6862963506918730334248) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553499295962) (lf 990868890211549196) (lf 138553499295962) (lf 138553499295962)) (node (lf 3375389) (lf 828739301277106188) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 9297843639466133225488) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 9297969755648862617644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577781927) (lf 134148203995172) (lf 16577781927) (lf 16577781927)) (node (lf 3408207) (lf 9002839851673342902292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 134148203872292) (lf 4630618117)) (node (lf 417827) (lf 9298275985030361579536) (lf 417827) (lf 417827)) (node (lf 51132458688525) (lf 8265069185507607035956) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135041812513980596) (lf 945863680263340100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81000834017446539126980612) (lf 94568939110444) (lf 8117459206319666413624) (lf 81000834017446539126980612)) (node (lf 3020251173) (lf 774704901438930972) (lf 3020251173) (lf 3020251173)) (node (lf 1761433) (lf 666607518017028104) (lf 1761433) (lf 1761433)) (node (lf 2105583) (lf 6789149491433807593480) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 1044956066809086032) (lf 99516339626131)) (node (lf 101167217918100) (lf 810740295527727144) (lf 101167217918100) (lf 101167217918100)) (node (lf 12987084341976450695248) (lf 1004403881905946644) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211559) (lf 7453367388276404027404) (lf 3211559) (lf 3211559))) (node (node (lf 85837127537679366701088780) (lf 6641584550441164013584) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094009373) (lf 963864884029259820) (lf 4094009373) (lf 4094009373)) (node (lf 16712016041) (lf 1044940128051331110) (lf 16712016041) (lf 16712016041)) (node (lf 3490135) (lf 7748542319452104507412) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 7748515307749944885286) (lf 10134560903)) (node (lf 92370185240710) (lf 6641602569237720039448) (lf 92370185240710) (lf 92370185240710)) (node (lf 1071978770998050958) (lf 1135009369000869946) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872528070710259417144) (lf 1098987168514957382) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 1116987276527599660) (lf 1098986069003108412) (lf 3154255887)) (node (lf 385069) (lf 1008892084880785436) (lf 385069) (lf 385069)) (node (lf 138003407855819) (lf 1004418174752014344) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034785) (lf 1098953083654373384) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893331) (lf 981897981551394894) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 927833887450169384) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 1098955282677628940) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 8264916043329066860560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 98959670804526) (lf 1663171) (lf 1663171)) (node (lf 2072749) (lf 1004403883919212594) (lf 2072749) (lf 2072749)) (node (lf 3162467) (lf 909818389160312868) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9731907719) (lf 89620667023388) (lf 891806189405831210) (lf 9731907719)) (node (lf 3825541157) (lf 1008889885857529880) (lf 3825541157) (lf 3825541157)) (node (lf 120410953375891) (lf 1117015860944044108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599003) (lf 1004423677276291154) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520417976457) (lf 123151745310766) (lf 7748524331441874059332) (lf 88520417976457)) (node (lf 133603213598867) (lf 963856087936237596) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398229021) (lf 860285394758287372) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227913) (lf 882782497342259212) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1117015865977405536) (lf 101715094462601) (lf 101715094462601)) (node (lf 136351858458792) (lf 837764092583591980) (lf 136351858458792) (lf 136351858458792)) (node (lf 6778560549) (lf 107758515421220) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 7748380189865518874644) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 9297969740255699828752) (lf 1269911) (lf 1269911)) (node (lf 15637995717) (lf 1008908577555300398) (lf 15637995717) (lf 15637995717)) (node (lf 8255332403) (lf 891817741928415288) (lf 8255332403) (lf 8255332403)) (node (lf 3187075) (lf 97861903990820) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 878294295977984016) (lf 107757508788260) (lf 1335435)) (node (lf 794657) (lf 8043708236831480463376) (lf 794657) (lf 794657)) (node (lf 129207314800843) (lf 98961147215924) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389566517) (lf 120952655151164) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624254603) (lf 92369915854888) (lf 882806686598266936) (lf 13624254603)) (node (lf 58827831894059) (lf 9298167903037351002136) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531287651155066900) (lf 105012756471820) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 17249050845) (lf 666607514057605128) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161240211) (lf 123156241842230) (lf 9002956972751445442630) (lf 14161240211)) (node (lf 64325255864357) (lf 8043555127638289121320) (lf 64325255864357) (lf 64325255864357)) (node (lf 138553297944732) (lf 1098983321835044876) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 8117396131735627300876) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 6641530507245635469328) (lf 14698127515) (lf 14698127515)) (node (lf 4094124077) (lf 963864884029079596) (lf 4094124077) (lf 4094124077)) (node (lf 1621353597059760168) (lf 860288695038050342) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3178833) (lf 945837291111677972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 765703200144965670) (lf 10000343173)) (node (lf 29140078370853) (lf 8043483061248158040088) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458639373) (lf 8265123228703135580212) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049483) (lf 94568939175980) (lf 945857082321141816) (lf 95118293049483)) (node (lf 33538124898317) (lf 7895981168451274506268) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711950489) (lf 122604673597448) (lf 16711950489) (lf 16711950489)) (node (lf 2056431) (lf 828737102253850632) (lf 2056431) (lf 2056431))) (node (node (lf 99516339626117) (lf 1116999922454822970) (lf 9003056058540317540434) (lf 99516339626117)) (node (lf 134152566751380) (lf 7896017203845363302440) (lf 134152566751380) (lf 134152566751380)) (node (lf 12987084341976450596896) (lf 882810540257738772) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162411) (lf 8560172032700990390284) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736230924) (lf 7600815242275805528080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 1135001672419475500) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 860288695306485802) (lf 7181262891) (lf 7181262891)) (node (lf 3440987) (lf 990873288056635412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355835527) (lf 963859940656201752) (lf 909818389563260966) (lf 13355835527)) (node (lf 126455045701766) (lf 7600833261072361553944) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535523155985) (lf 9150566947541339553850) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249018101) (lf 1004418179181199434) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 107214463729710) (lf 945866977925742652) (lf 9731956871)) (node (lf 385041) (lf 6862999529118679597084) (lf 385041) (lf 385041)) (node (lf 9224371956933029675162) (lf 1044909887320743944) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050849) (lf 666609713080860684) (lf 17249050849) (lf 17249050849))) (node (node (lf 963853893275631750) (lf 1135020366734786638) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639449) (lf 1116985074618302504) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 1098983322371915796) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 828743699055018004) (lf 3522871) (lf 3522871))) (node (node (lf 270351) (lf 837748699420803088) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 1116991671687872558) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449731119) (lf 882803389875388466) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 828755793682972708) (lf 3211625) (lf 3211625)))) (node (node (node (lf 84122371432581) (lf 107212853133340) (lf 1044928579018129450) (lf 84122371432581)) (node (lf 57728185999397) (lf 7600869289869380583448) (lf 57728185999397) (lf 57728185999397)) (node (lf 981902380672499858) (lf 8265105228598277226574) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 1098993770618060882) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970662170764) (lf 138549404860462) (lf 8117477227315245695044) (lf 87970662170764)) (node (lf 8929061900174174208146) (lf 7896134290838605381660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510321693) (lf 105012756185100) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 945832893064970252) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 5756068777307456864272) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 981879282806931500) (lf 1531963) (lf 1531963)) (node (lf 1876165) (lf 111057050353700) (lf 1876165) (lf 1876165)) (node (lf 3293509) (lf 765693305882492948) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 963849490866290704) (lf 1237135) (lf 1237135)) (node (lf 15637995657) (lf 119852807847982) (lf 15637995657) (lf 15637995657)) (node (lf 16443662547) (lf 945860937456959544) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 882806686598234148) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p28077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9a358c8110d61201e40586b08fb7203c35847d9901a1ac23ebc8070d61152e3eb854a8e4f1f6c2a547258fb2152a0f5c72503d51c8e39381ea8e3f1c8c0f546ef8e3e07aa004c6ef00111bae37580088dcf1b9c00451f3808e47b2266c5270999132629384c8894714a425144a58a521292227c52b089d105e1e7841688370f3c20d4415879e10528f8c5250a7514de29285368a73149429c51e187a647828eec52f23b9476610f91d8a0470f0c811414b8a5e052a12ec23904b93a4e1e98e92a37308ec8dc5039878640e28d9c3d92365463e2df918ea2fb0f5c8be51838c16460a8b9c3d722e545de1eb9176a2cf0f348b351538a26454a22dc53308b50ab611d82ac856308ec15842af84760aba8f7c3d71d25136e29784daa3db0f4c1ef442b87ae10aa212c3d70849108e1eb84228c7308f431c44558a661152229c53308a51166299845888fb0f6423e439b87860e6a1cac3c307290e4e1e1839284b308e412c425f8472097a17cc23d05f10bf611e82fc890b0f64242447f87b211fa12bc23904ad12b629884ac860308f418042fb847a0bea17fc23d05fd0ace11d82b287e70f541f9442787ae109a214c3d70851120e1ec848289c714bc27144df8a5e137a26ec52f09b9138629784e08a8b14b42a251db87aa476a8d4c3d92351076611e81d88fbf011c3ef51e3a3c604028f5c16b23d31f34388c7f10e211c8639081eaa3cf1d743dbc7d30f6d1d663f88758a3cb01741044f79844e04027b9cf731ef1478e02e825aa3c315fc1ef51df8b9e174c2b451dd834e052a8edc0650b320fca8ecc5250db614ea82bc6db09fe04ac8df917923ad3dde33b85130d4512061ec84809ee73dcc7bb849920ad3dce248848d1ee5475e10883a1032606e28eac4912219443e24c8491221d474e0d380dd0411474636b8529239211bc3dd87bd10121ffc3e487b30a76077425151cf8dae13fc8df91cd8426472e3ea81b90e3b1ddc38e51c9832e19c423784c8a38f022c8e2c227031d408e33c83949ed33da48108f630916408a29fc5250a7d470e2f185e10ad147063e687ef8fe21fba8dfc525042613fc29d506986ce0da41ac8a4a969b3f2c889848f227912063058480950b2d34542505b833602fc0e74f799ef241a4247905aa1df3e8c877848f21ad12060908480a37b3cb4770848f1e4946ee1d0893ea3730f5c2e68568872f0f0c1cb51b783da07dc0c747438ed61d0a5a6c36506ae2d328dac1f50406063a542ca8506aa294a8d9c117090546c6009801b012146be00b8090a35b14c429684c2a35706941cc425d80b209728d4c52f0a6211f22cbc5970b261b328d3c221031d434e1ec8117090140e633c83969ed7100c8694f69a0723da42438f6aa07312542479038a2db1b748b651a587b212028d1c58700a2168403891a18fc21be63e386f89e8f3d1c7a784471ead43e687c9103088e442a8cfc2390b1e09621ccc3c3073146761e186790731466e0ce81d4a3331b4430b8690a32f088c06280fea32b15bc2d05193887a10ec21890fea29703bc0788e969847452c8c9835706d2308a8c9d14b15020d6453e5191878617f43008394a31f08d404b82a68eff1f1c3bf470b8f8e1c2a8c6c599229d462e09781b888af14b40708456a3131b541e44edf818a02fc76f805d004d461e21d80ed142d461639f87288e9b0f54299853107e50a9604b82a482071fdc3a640fd820607c407e5183824212128c0c6f50ef545fe01883dca2fb027c212474590121d128bdc5250a7a06dc8bcc7cb0e331ffc38c40d38cea19cc2b440cf819e0034069425b8472096a8bbc09f084d453e11c914ea2eb06542655173813e10a28b8c7730fa31f4c3e8516f8ce2065c1c5516d8bc21b328b5c52f07861a0c36641d98c16048417e41d783ae07b40ec51698ae2091a8b3c58b00a60fa28b2c26722c709148b0c06f22bf1cac37ac7f90de94576140824482fb09ec15b824482e705f40b98208a2b717b42f586cca2b305bc32b91578e261f4c3f9514982a218fc1a586570eae20243f5414b8cee137a0a2c14b001e0512089c3d70b9a02a42134111822604441044735a2ae1cd276fc1c1038e02fc10481110472032c01381c1038e3b7a3c6c23d0666452239ec53308ad1bc6378873c8f131cec3c1c7c70f111ba63fb878c800b1ba43c14001800a00042c48252a2af1fdc3ee47df87a6455a39fc7f70e7d1bb637687de8f0b1bb43c247378e6e1fe43a751578b020f7a3a8c7f70e691d063a887e90e8145563e787078fca1c1a0aec15b02ba009a0abc15902ae009a8a9c677033e137a8a8c5790bdd453e032825c8c730cbc08a82fc8c6718e42a88632a29b0d841a7835d1699452e1b0834f06be2a128a4c1150c020bf28a2d145216210d485d5145886e10fc855508b8472006c2ad825e848b08c41224ff18472156412f43099fe20c248455091a28a424418283171fed4246848830720250c26184901b060e424a7f8cff106360c1418b8ffaa28f252c2378948a11f1aec359819d072d0c26184831f1fe5422e8458ff1a11e0c3c1928ff0a11f402c185908ea1173ff48458313215145168469005061642928a1c05d1dbf01841044e9f8d721acc0d484de9d2701141ef403380860522016c02d006600ac0178ede806700b474f80351d2500b6016803300723a528a0c21f0791) (q (ReplayFast.packedGroup 6 0xb5c60b529b88ba302c16b8bc4a50f300c16b8bbca50b0ac4050809d01fd4a0e0ce9038a4d30d3c50152678c0218d2929c515044a466a928c19509e6462a5a2c6b31689489e0dc81e302cd486e33686928ec71d8c0dc5215889a47e63cd87cea2eb045417c5169a3e23b7c3484e9f81b2035c6054e158da6485262fc3d907ae1372622c641069131060fc873c987b19bc3368c5e987348940dd47638e361d8a619c1930cde489c0dd4c298e221c7a5efc18502892e569128690968b06a49298e9e95cb02dc382878095031bb43bd49f580ce092c487c59d05310b3e1678c4113ea243c622920f15022b924fad26913ea4a0c8b48b4517be0b5c5ca85d7018a3114572821124d227d436a82cf18821b94115854509ca4a0c0558bdf05ae2e541648c2903f203d4942876f07920d34943829298530b3c620926913ea08ac0468100859f0b3c93489f5121e31146148e1515c930a61678a81876e175c5ca490fa4d227d41dd890f15c90b3e93489f5059e2b94111921b18662f7c9338c28859f49a44fa82cf187a311436e91f92436089c5408c3308ba30e48ec85e50faa17bc3ba85b922ea2d1261ed26913ea1b6c1678505243607c41138a811866117461c91d90bca11643e687cb07c20fac3da87e7187a054c25286ab0d25486e93489f5043e1b6c1678c3308ba30e48ec80e10faa04043ba921b079130a616b8b948e43054c3904911844a4942487c2231222243c1dc83a3172a30a406291970786067407e81cf040e03749498115072e423c35f9299880e17ba94bc0a905614a5602291e0a4bf0f0c92f5293807e01540135291830a130a947c05501214a3676f91f0a51707e4080521b811a486a936c5d7019d49ae109812b24da46fa167d26b059e385694180c51c294a260cf851103a94a0606e80fe859f38542eb82cea09f06a41cb42cf859e38565ca82d717bd0b3e5728c45077649ac9408c4104564a0c16482cf22d22d12167d07b188a2b9461980ab0a1a3854108926b17be0b3c166904f251206440fc81bb02021c5c044828b0dde2a040a290a502c63e72944c0ab0daa084493592850ede0f241a692870112308a943c1010536037c2d4825ea50b1b5438c87e724b21a4c614866b07314a0e93580fd22d202345a2528195ca3114619850d21ce14d429043ed87da116293fc12b036d49f63de87caa4f71c6c3b952798dca48d292ac19324a9486e5a28365243549de0cc819b004d49d61258298a4ab0ebc92a52738bfe434a3cbc7bd0f2d49c60ce919ca4df14fc936d1e902e149ae4fa926985be2f7a933c5010bae3112932c6490d99498e20692618bbe113292fc67d072e181630286cca4bb168492dc6ed0e5549660c983a1037541a61d79068a4af141436983e2a4ab19bc1c6525383b20e5a928c6e50a89493e2e382aea49b087c36d853ea4971f9c3b75249827204cc013520f8dbe483a923c53f23d205ba922c06704960a5a921c19303761c643e58538a4831ccc3c0523f8112089c07c923d83fe063a91dc671081a132a040c081018603f291cc3c922fe05ba91bc68309c548d62dc85eea467023490f52318baa15a2917c0c3017a009a916c52109c141a633785050da641a207cc089044e03e2915c043019548a606f81008e431c6439052278d26489638e8804a44716e44045221811a03f290fc0e1020148760458f78a437022c540521981c211642f7921787fe040290ad06907c5484e2c7825aa423054c0b7520f844a14542a2520da39205a2905c19f09c1482633684caa40f0ff408052058ed6200a901c1a90d061382900c12b037147fe3b987d10a7d1c263848772a3fb45e40dd51fba2e20f8a8bac6db22e947e62818c32a3ef00f48fac09f01a1474e0dd917907c547461158544a3931c64387517f8e261dca8bdc175041145d61b29140a2db0654336846f099145a616d8bdea2cb10d480f51498fce201a834c6931dbf1f9c3e547438fa24762393c7430e4d2a163eb87c880ab015402b8208902307ac3ed480f8bca1162406c0150121202e336853c901317942f747ff8a0a47c23fec7e70d2d1fe60218ede8fef18f48e847f1842645ea3f4c02f22c914ee36b853a8fcb0d6c8a447d38a5e474a3e3c527239119d633a916c87bf0f5c1ef47c3a0d22a123bbc3cb22fd0a962df82a48a7b149c8ba4473846245a20bec57102f909061188240854708d415142a7846a0a9a20ec3cf08390f8e292853c879b0f341f143e9879a0fa2129c23304a510661e78418848f08c412342438462090a150c23505410926118824885df08dc17743dd87960f721f2c3cd07c90f9e1e683e687a30f4423944cb8a4e132a226c52b08991c8e3bb87228eeb1ddc3ba47658eee1d923afc7770ebd1c563bb871483d71f4c0f5471b8fa61c6a3cec7d30f391dae3e987c28e131f4c38447138fa61c4a399c76b0e651c163b587048df71dac37d47538ed61d4a004c7c700111e963e387a48e071f1c381479b8fca1e6a3a3c7e50e8d1eb63f887ac8eab1fc43aa47b58fe21ed23f3c7ff0ff91ef63ff87bc8f271ffc3c947d790121f5a377c8090ddd1eee40487ba8f6320243d8479590121e523b0c8090ec11d5e40487568fc71f8c3f347698fc61da23d1c7e90f451e463f487908e971fa43a546ff8fd21bfa3d0c7f90f411d263fc87488a971fdc2a546e78fee) (ReplayFast.packedGroup 6 0x1264692531780a201c2989cdf326170f1470453038cca3082980c03902ca09f496552fd81d601ba97bc5590c6d36c66d88246a4bb49741214da38786095c12c80171b454bc61e182fb05f2156400b825ea3470f0c72391a31bb9465604e82b2a2bf1cc43bf83dc9b73155c12f4db78b9a02a41594db1a4b6167a20cc5bf083136b600591ec9b57131457c4da98802369a509c4471425369e36586bb0bdd368e2ac83009b4315c492e84729b3f457c1224d9d8a56036c0f54d6586b22622004c0090e6116662cc8d2b80ca097a678c557002a097a086c5c522e501360868d2b009a368c02391ed009a15fc6d14cc1802a032a026ccf11b620434695804d09263302678cd65009a0c0c9818d9d1b4615dc01d82490e621dfc1ee804d1b3a368c6d5810d1a5610ec2168cf11b5217148b984cf1b4236b41e28d9f066a12346dc4d9d821a34ac6cdc04723c133066dc833523292cfe3988703017116062c383cc821b04346dc84991b4615fc2c045ab899e45ca2c0c10d1b7212646d193170e624c046db86f91aca00e4749804119e2330414083f51b4e36ac02880ed00dd04362c0810d1aca00e40268303262e1ca439881030e1604c42be85ab066219946d08d9d07420bbc2f8930b0c5d16ae6cf8125009a16ac98d441b812e16fc20d45aba62e1cc437c85811aca00e4988804119e2330413e92f68b03013498e8da125fa0cc46ce812b02c23594181866506f6098496a872f0ed24c8c59f8db1092a122c6d18dad07a616042ff862f0d0a0f041c08d9b0476171c2b485ab052d2cfe9788db70d422cfa978c161263a19946b2804d0606368497e837b04c24b543948005264633042be81030662367408692f11b5a17e4177848f0702368c9898d9aa5e317fc978862f0986143c23e53238cca4b946d18495091e36c46d685ff26431a8498fc57d0c5d4c76092804d1b3e059466092e52637368c2478dad260e0cda98cc5f105dd4c5e9818d650072013418182490aee15c46d18db7080a33046b2804d06064c0c13c92d4a62b161c2a553138786171c8f0800d05654c462c08e92a61f1d74389816aa61b06141bd53039aca4c0c15a92faa61736840d886a11b614c262ff862e967f15ec330862f0bfe36b42478b3e821b04340858dad1b3a4c1e1e193058242182c1805303856e366a97ecd65056a0af497e52f387864bca980c499167d4bfe1ab8ba4a5fb366c97dc3c3249d4bd656d82db156146568ca8da0a347180417d4c2b874230aa026c04d1ac946561e28d9e83b31bfc396404d83b2367402683111a560c1c6cf83131b7212e60c284a58cca0de2026c04d167e468c026866706f20614695848f093236b46dc85ff0af618d2026d1a3097209846db857125ea368c01d84730e621cac37c877f0dda0132019c1cd006501366d1834d097209841ee919506f205840478cc100e201cc0268051094930863508632894b12e46db82611b56118c25e84b70b3e308461d85850949479e8f392c0a32b36dc25c82610c9e46546d383fd052d4be62ff86a10c6d4bde03980ed1b554bd625c829715cf15fc0204adf95be0e8c57352f3813a0ab2978c4a1094e369c977c58700a20fa28d1d1a3097208040f992ef011e063a8cac58723294bbe25c91a303060a4a973c4a721a5468e6cf8c232346198497352eb822e051a973c29509714b962c08040a347367c61186bb0d8e19a42dd84b883b30f0c17d81d922ea18046d68d2b092236e225ccd6525ca12e459b82db17ad2cfe2008da2808301048f644b9a5de0dd40b0834d1aca4b9c32792eb030a199c0c684b91a5636dc66080390ae20a048d18b3f0c820554252d2c123ce1292977d2eb1b3e4bb426092e6a5db0d541ab8a48a5cf4bac167837706b2367a972d2e525ce3672975d2e51b3a3594973c3070626367c9738db8a5d306141ba52e78cca0dda972c3c305f645d43008d2b1b720ca46b252e380b2095a970c3b523114b7e33787d6a5bb1d5c3b652dba482091223cc47909591826237840d09de44b2302c6090c094b663378692a5af3e44862832920094b5601c8240a5a702c410781baa5a31b948e8526181b64982967c63d02a6129290ac21d01b2485429f52cd805e09f42ba831f259701c48af8246a59306a434184dea2d31b4c8b452c781ba037c013419b8336066403fc07f00ea009a962c1930cde0e2a961c4e9081a117489352c18c8205541a552bf82a618f425152bd8a1a30ca95dc2eb2573183c19f52b78a0a30ca76fcedf0d2d30ce1d78c32a56b4ad4143827920114ad6763827b1d5938563378e14a56714fc957875f0fa94ac61788396a3fb47f48f8524786b6491a957c35b02a218fc1a547b78c7a4aac3f987d10f6e14fc0ee84a2948713ac52152ad843205ba908c21924214aae31e8652a55305440a98b9ea48f05443d54a8d8332073a08fc4fd15f9046e08f811b041128f6280850309d22c323d7c7af0a02141451e47af951a140c52147ab8dae1c5610c92468993002c00a80d0893f085c1da86d506be0f220b4c49f0f561ebc3dd87150992078c0b452a7a54e28cc22e8a22a54f118c22f8c86a54b0f0c0ce8208a54714442a243ed81ca17941f652a1833a0e62340c6b30cfa1a048a88568988b0554622529f82be082294ec30322ea0c2294dc5c705614a1e36e92230bae483c943929b17a2))) (q (q (ReplayFast.packedGroup 6 0x1ce20a4c04302920bee00e80d08547133c8d942a1879208ce3fa865282070074066409382061ca2003c4b9055a001c704809319fd04c66ce87da812734e401d85771bb20c4466a8729198e370439f804d04660adc16682a51c1e171424784951c2e16ac70e400789720ab40f981fb000e341467b8ce7039e00ec2bb830b0542092439487310e16024c19b833f091e12546888d671a29024e085804d05f60d0c67d82a302620e841e5804d04660f0c5ec824f0dce024c0384131821604c424c8161094a347a151c3c317120e8455a42a1856a0af497d8cf2800f12e4156800705420ab46ee830b009a0f0c6638d511b850a8669f8ddd066e0cfc150830b198e15f46e182bd0702042c02683c304c60b3496a8b2b0e520dbc08193190c5d0a8669f804d078607cc0fd8cc70d42370c71d81d3070206c46c8400799d60cdc19f80071a5e123c24a8de31ace3792003c03b0aee0c0c66a872902061cfc6b48007056a0af49798d2c800f33841c08c1d05460a842a4800705dd35c62e285da9ad300ec2bb830319aa1ca4081873f009a042c6b482bd07020bbc2a482cd054535a66638495091e37246e58d678afa17fc35086650c5d335666a804c99d733ac69784991bd6123c6f185ff092a37943508d338afa18da675cceb19c2123c24c8495198e37446e48dcb0afa4be2692c6650c6533ae185804d078635423fac7750fe912e61568d691aea33ac98e8d33097234946b8830d009a0f0c6638d671aa30e046a844b9855a35d4675931d1a6635c46b68d691b0a0c3c25c4d85878635c41568d691aea33ac98e8d33198e359c1c0804d1aa30b345ec44b989723652699cd331a4a35b419a8d95008612342498d851b16045c0c293269a6735b46b481f303f6049419f8d3303a61994350857d0c5e17fc2478d848ecf0f0417781030ecd34ce6b88d33009a0f0c1c08d511b230b345664d51870235b402683c302563074537836d031a2cac664c26d19753076166804c95bb0eec5d942fb878630741d08adc855b0ab46648d9505f64c8a699ccc71acd332615693071b0a12346ba42ada60e0bac156856b1b2215dc2ba8e352346391c19986011a7e122c6648e3a99b3003c00e80ca88e7013c13392ca855b0ab466c8473267133866638d2c88e7338423993070932123c24a8e791cfe39cc2bd86011991336667082ad260e34cc6a8849905f64c1c66c4d51891e37fa664c6a1199134ce6a88d329abf199c1bd4d51a60e354417d848d1abd3536131804c85f70f0c300833105f5338615693071c6a34fc24882eb2346391c1989312855b0f0c8ba832f055a4c4a66ac263048d0ab63c69307055a335424683c51c2d33561e28e24855b0f0c8ba832f260e0bac156848d1bfd11ce02683c304d2162466a803b08e645d41818db088e7335401d804d04d24c1c1e18ce11aa212346af860105f60c0c239417d8e6605f2670ccd519c200ec026826908e711cc39586ed009a16242cf4ce199aa4c1c1e1830306520bec3008cd9891e39fa66ac2eb07863354181917523460ca469f4cd59a0a01341348cd504860ad4979933299ab1cac376804d0b1209a42cf4cc78786171c8ca4cb580de46842cf47b98e461ee495f42ad9c0a1e346ea407187864cfa036d15f048d01360268da91b4e467c147933d00da0ab465a8071007600c465d4071a63a01c41818317060e4bc46ec40718aee467c13082470e621be42c7825f0096467c1308cd500e2331a66accd5198f467c1478cc699ab05842c7825f002e012c005919f04c20a3466a806f01d6347c0a18147039a3a2419c848719c133562c7825f0096467c130806f06ae0b7c1b4866117dd3326330862e996b4c2c99e42ad80da4cf42c7825f0096467c130828f196a35d46648d3f005e059418e80710dea1cac12082b5056e0ab46e14cb5a33e0a3c146858f04be005c025826119aa15dc01d8cd9196a4a7412387310df2353294ec303060e4bc46974cd9891e3364670c3c3260e0c043008e7e99b315dc18e9301040207cc0c7833719c219846114cd5a33e0a3c10081f3051a063c6928d95091e36143309307066e308a036d33d0b1e097c00a804b0016467c130828f19aa01b498d8573063e00ec12387310df24a7466c81651a9b01bc0788d4ca53b15cc01d831f048e1cc437c807119b3126465a406d9aea332469f8575063e00bc0b282470e621c2c37c806d01d203ac68280cb035612440988e3502164c1c6ee4cd5a67a4c2c307858f04be005c025800b233e0a341478cd5092612346c58cd91ce64c1c96681610672051a66ac58f04be005c025800b233e0984146828f0ae6183c1e1848d19aa4a7498e803b048e1cc437c92fd198d4cfe16585c705654bf60388161028e0ce498392fd1a213356246860f039a050c0a4816106724c1c6c292cd19a94cf68cf828d1be6467c146828f198635b401d82610b1e097c0258577267e091499e8730a67f0ad415b82ad1b7d4cf637c806f267703c46fd47258f061c9299cc3c51a71331e1e28cc69c83272416f8b7299e3155c2ed42ad87860abc67882ac9b2336442b8856f1ae9364672085771b214cde16f8b10a66b166420453339b860af470453318b0e167a997c11506014cb60a992ab2657455c0b553298b8a45da993c1cd02854c96350862ea5db4bb459b53239ada4c761e28d70a637) (ReplayFast.packedGroup 6 0x225a8d7c3a30776220283dc2c1056e41ea384c45f01b2086c8c4870901e546a616b82db1135468e00880132385465695a8277050a3ad25abcb5708c22d728c2c4cf0851460e27391d8a2ff00fc0c18146a2eb18041988634a2bf18fc1a4515d8a22244284ec3e323f2113a7e4c19f09bd3e1e36186bf0c1a470a74dc05f04113a4614192b49d13088c06f82089d0f124c24c8fc884a716241294e839d0642741948f869d070c4c1888fcc9cff085c0b5486189da47c242fc85f10c215a273ec2110436085c4bf4e798a4a14a46484e7388de13cc7e24e6b8bde399e14b8e5f8bc6097a2f3c5e70ad13966300862e9ca308ac07f4e47844248fc04480c10176055c0c74e45832a084c0dd4e3b8422496271ac6d72555389619483151ad5385e16480cc9c1f0cc417e4e0d8fde194a704c7b10fd537fe13d82469bd712646cc4de78f061cc26eac6b90a5a14c436291b51ba93576298852f1ab936c62b8827b1b61379614082469b5f14c42998daf23b639426f1c52d0a6204948da84c29bbb016412f4dd98b3a2eda6eac669098537463a886f29b97157c2a885da9b93171c1648dc3813a0ac26dec6651b8136ae6d58307062e376a6d5cdf10616375a6cfc6fb0f1536461608e0c9aab398c2168e6e9a9709ec2424bc18ae209ec2cf4bb78d921ae42f74a1d839a14b429785188fd3081c0fa8100849305ac11bd17f0791041602787e8817333dc05c8105143a121450f87310efe366c01a85711a3e14b42978d750a32145c0d585d7049208dc72f848d1cd5092650f8729058600d42b882310a5e14cc7188e39176e392c70683cf012a17cc2a582490822103c5e04d43822a050250fc0350ae20b0c13d8244943b041450e8037143d28760828d9b143a35e468f848d1b112b9622383e6943f366c6bc4a1d8172041450f8a1d1aea39aa50fc2c51ae5287650f84351439287e6cd8d751c95287604a84850ade35d473883dd01de2b923a6c03f235e051a385c589009e09d412946eb8ae24572263c63f0fad08de21a83dc820b364405cc0b9098e35646a581051ac635642498d42820b12140828d55098a353c055820703ea14bc29983f50806351c65c80fb1b5504161e98095079e14c429791831a6246a423f82370ab21544082801700821d3465c8d471a9e00ac22380510dd61e1438544c7817202ac103852d03ea14bc29984c71b3e347c6de83f5080603ec50e8e6d1ca2335c22380ed1442139c50f4a1d8172131c6cf8dbd091239c4055820703ea0fd42018e5901f6339422380ed143937060c291ac9b7b347c72f84891cd5367e26380b91b3e347c6de84931d0536f626380b9090e367a6d2d1db0811367e68f8e4b091238e25dbc5310a6616242c38da523b638b24d5c5310a6636f48ed8e588e0b347c73b44c781723a3468f8e771b36123471f44719b6a476c72a40b9890a26ac3ef8d9f017238fc21a8037090a15bc68a8e770e0a2edc30780ab0bae131c2388d8e898f14b429881f503fa131c2378c6d18e21b4c34688030fa246fc0ea8af688e31c1405585310a5e31ac63a847103ea07f429781d51c422be41d783bf012630bc1998de6976f14c42978bb908de2eda382cd8f058e388205ccd9f012a345421b8dc10ade00dc24383dd0f021c146ca80b91b120b1c70d4d958a5a14bc2798d949b8310dc68a80ab0a5a07d40fe852f1c72131463984ff03aa2be26cfcd151cbe398c2438e3093573454055820703ea07f42978d591a9607446aa84c51b3e121c6a192e51972353c07d80ed1355367e6a58d591a2a355426284370a5a14bc6cac4ff18e50bfe300811506660bfa2a4c5770a913616297853322f91bde37b806e87cf014c2c583e69abb11fc8d480170ab21d3250ec5310a5e14cc50e846f143d347610c86d723e233c68e086568dff15346784485890a39f468f8d151aba36147484485890a347437f8e91252a365237fcd751d0e122c24386ff1ab912162428d751d0e367c7228d15090e39f26cfcd750afa33dc6cf8e669b5703b42238a1e9b3f3a1c21b80ab0a6207d40fe852f23da1f7c0078d5d03a211fc0d78dab1cf935d63508d74890b3a442428e871b22347c73e8d9b1b2b12347224d918156344629681f503fa14bc6884d858a6214bc24c84911c8a39f48f0800f08fd12167488485092e3572242ce911a3e122473e44258a6214bc2998425084600742af84849aeb14b429785169ad3180417f4d6781da111c4c74d518a5e14cc2128423001a153c8f64d3f8fde195a69cc5310a5e33fa54fc115028d2a7636086b91a721a8a51fca3f153e2a6c2828a9c953f13b427c8a9e9a7314b4298862b098534be36086b90d451bfe3ef8e448def1bfc37b4d2da4961a42039c02b01d60b0c6cf80729a3f14c42978d049a2b17fc8d44d11839e1462682c11708fd33fe1ec918299ef14bc2998cf38b8a108a675c6d30d2d339e34181a90731338611c82949487149427e86150a7629068e08652947f28fc5218a4095032a042cf4b3f80a6094a124c575064a0b1c59f824899ab19dc26d4cc78b8a109a60ec5cd08512cae33b86cc8317062c0bd82088e7f145c0cf85208e73067c271470b8b0e01441f346e78b0e1682153d185054d152601d8248897300d40178e9a894b0aa40d283928127043c18582ef012609221e5c33324cd0d0e12982e90e96)) (q (ReplayFast.packedGroup 6 0x4da63688b19163a18544e49373255541962f291e31fb2419489dcb2105b62e027ecd13b05b63f645bc513ba2762c628f1ca4505b62952832c21f0d0a1afc1b4939f264e1f341d18759278e0b6c58b92b5270a0e5a81ad03504c6419289dcb2108ba2c6a12ec25d23c53f665bd845d170127ae13d826f1fb116ce143826d04f23f722c2c9eb0b6616149df82d7097627a24f5c5b30b0a44ec16b89eaa27716cc2c293cf0da2085c16b8369077227841e489d38ede1f9c4e4c6d10c2a4da22d9c585279216142f293cf277e4e5c89d89c90b6627642d885510a9e15f42bf937d00ce273c4e886152722266c8ae84af084627544e9847d081a11bc89753918c2a0da409583bb272605b29bed37d052d44ee36a835f093e0ed43b8876f0fde1f9c3cc84bb13b11e6630b93908b0b0b949cb85b1277e09849d993b905be1e649e293c30bca2dec2ee85849c1b02c41dd87088b0b117c06c85b10ad615f42c2479985be1e6425d8b828f334ee42f282df0f322dea2c2c6d104c2185489d903704861cac376858526620d3488d83fd05351e6622f836301b215ac2ee857d0afe174c9da86170da244ec88590370076091439586ed0b0b4cc42cf844f0b0a38343cc53bfa7824efc9e689d6a77f4f049e793bf272e179410c93d305ae27844ee93ad0b6627a41b49313077227ae2e989eaa7a708644e485b313b20da42e993d193b64d144e553cfa796260a9dfd3c10bca4efc9e782d7275a27829e7d3cd27960d7c9bd53cd85ae279a9e5c2d713094efe2f2898313ae273c9d493c90db6085c9df53c98ba6276a9e0c2e527824e5c9d993c3278a4ec410e85e5273a4e7c3e687590d7e0b7c9e3c369264e0e8c1dd8b77156606741cb82eb27062dd29e2c2df17062dcc2d9c36f0b654f0617285e527624ecc9dc939d27824f0e2e993b4a783087436993bf8a020f8c9dec7d50eea127a9ddc51324154ee616f8b78a76f0b7c5bd53b585be2e129d9c2df14a94ec616f8b809413283422e8a08a75f4a9c50c53ad93c611744f353ab935a11744d353a993a2273c22e89d6a74f4cac32953a58c7e4b7a9d1cc0308be302a9d0d3a11802117c60453a188c2118c5fe539f8dae14fa9cec46108c62ed29cdc66f22d14e668f58538a72f4cdc4d989b585c20b6c4e349b3a66e26cc16b89b4a66f0b9c1729336a2f30efc8bc4b578a6a118c5ab514f84ba453c2044ceba51a33aa9b3c08b26cd4e560aa84a29dbf141491f83bf1dbd4736095812d15693fe692292469edb47341f14e839d063db47fc903c9b3f01449778d9f00dd4e4e368870f0e261f9c3f993918d1e1aac3294ff9862a0ca47fc473b8e762cfa9c7c6d309fa47c29c6c70701e54e2e28283bb22e14e261ac9300a70f1394270538585d62c549c1c15122bd4e0627084db034646929bfc4e50d454df620484af23b54dee1d89318a6ef140c9bb53798db64dde8fd9140a6eb1b5c95953738fce1fb2959c21925653db67418f6ca6e3143c270536f970e0ecc55b536d825206f29b5c63f06b6195a9b4c5070d2d4d9e0708f78985330a40b553658daa48e211bc21702520ecc11b816ca6c7047410447fd8ffa1dba9b0c63f02a245629afc3b322e14d7601786eb00a245828abc16f22ae194a96dc03b048d077601d81dca2ab45540794b3f8b162cfa61cc211077646220eed2db236507660ec824483b7065461c921a837b06f40ed81be82e312f41bd416d82e207740b65227841e141491f91790f9a1f2c07587110e32489a9adc1e303714d663ac915ea2f3141491f9179037d4d5e04587c2a6ab1b640a89238a6a70a141358fdca6a31b6491c534fa69a3b1c1378eb6a69b0a1c136904aa6970a0c1358ea8a473085c91c5349813e033202bc05709594d1e754826f1d691cd62c4870b0e6a167a96ec6d9042e4b729a2c63f14854d0e10c863f02a21b5c29f87cd1f5b1c443ac87ef22be05ac18a86529d0f3eb47438fcc865b04b430d832ca6831b4430b8652902318fc0a888109d633bf40758eb0a67b1174993533986c20d3c5d2478382a21c5239dc73b0f06459a960c75925814b7695792dd07914cce1ac8a588b671adc361862d0b6619a21f4c00507d134fe1e48d3f0ee14c9e10b9312a647088c1158ac2a63b47ac29f531b82d6078c0da5319843e4c4a8b8d1d922e24502989c6db23fe45028d0d1a100dd2a163388a84a617054473f5307811e0a6a980c63f0cad4bf619781cea30300c403791810eed4bee0ce8396a5f3276c1d189cca5e7185c1b090a8a5974b2c1da839d17654bc659283a3162d05260e68148a59b0e6495081a501a14b2e5cb83a317113746018804f0e16374403752c58446073a95acb2507462c5c0ce929c800316242cf87dd0fc21d443bf800107b94a8e54083dca53b2c941dd8aa0a5131f5c3f586528ff308e43fc40938bf2024a937c21924dd1a0635f868080e709e40394a438da2290a90ac4612429218610988609c8b13b47224de58ae23792931c0db24c548ee0cb923aa2db13cc8b6453b8a4a14ea8d9c57723651bae01786ea9b2b14246ca44b9807612e223cc64908f1499e1d792c4a4b308949515257844a4a2291fc21324ad0a9611a82a4a2831b6c8a051e181c2203a8a9c52f22a546ce01d83dca35f232c463845d11a541760f681f901fd161e2c3858920b925068d789410742) (ReplayFast.packedGroup 6 0x1adc7ec8ba98b724e4a39bc5e30bc21b5c10c88bd0e6e27525d0c6bf0d6e1a8a1c1c219273e1f243ca838316e64e445c54383a8060e745d48bad07062eaa0acc47522a5053e9ac8585029e4bfc0ac4b9d96ea2e745cd8ba10707117493141598bca1b5c10c85250d7e1adca05862728121a8c27291f10a321f343ea8759209e056455c8ab715662af40a8915f01b60e0c3914159874205645cc504f85e6413aa05c9d502a21a9c43a8873238550261b493c122e14dfe8e191bf10e9053e9ac85ad206a1b5c10c86bf0d6e47340a7936f02a218fc0b593a70e22183c3e6937ea39723248e1414fa39a086407491410ee21dcc38887550fde1c6c0b5816d03c6053c03380fd015606d45598ab505b6186c19691cb0ca9501e3188308a80b06749ff53e38f961f9c34653a9a7fe0e540d2c1a505614d662c291c18bc2176a8c1d3590e3d27d60ff810093ab230445f91c291bb07fc07f473b91b623742b445ada72e4ec49ed89c70b5a1cec2f2836913964ea44ea423386d2127c30b823293ab08649cf91c113e91cee9ed89c7276208649cb82610b0a17742f293b701b211849cf87c90f2a113c97f873a938f4ecc4c145ad869a4ec42c293e3138e208c41091c306f2272c0a8863f0bca274436b82190d6e1a9c521899b13b6189c7bb89d5253a273c2d691828bd30ecc2f453e3a76208641a6939704c216142ee85e5276e0364230939f0f921e54227873b85be08649cf87cd0dae22e445b8b7523864acc9f1873aa8070e745bb540185be2aca0b3c06702cd27d636b89f4a7ff178435f8397073208f417982b10042470a0acc1510d4d03e611386cb0d7e1b2435b859704be01740ac80f90412063c0558191024a06da1d3c193074e462a8f4d1e923e14ff610c8a42a7f7185430d8b968e6f054431f8736a7f3023414c535ba6b605aa9fbd2df0cde0ebc933c7fb0d21201e3de88068ec7499c1d781930ec54fd6046829aa39700bc8b086ea8bd3086409586a709fe46fc0f191ca8bcf17a42f353f3843e4fca9bfd37f23e14fce36d83590a7e4f8c3e653f185e60e5a9f7c6d10c2a194a9f6c013004203429f5c6cb0d924fa60888142a7cf2e6c5c58abb02a218fc1068736a7cb186c09780b11dd9092610b8248a7c71fbc0aa860f255522f645e88bb0ad11cde096861b274d092609483b304910d2e0218142869318fc0a88369042e1f343e487d50e221d643f787d70eea05ac0b7834b06924e241e4812d024e013c1c282530e6e0bba9f0d3bb17994f7e35b86c306de189433452ff86d24bfa980c23d07b2182c2b449f5a566491c4fa9300a583212c4268568a3d7235c46c8568988b232c46685688947234c46a856882ab19040aa86bf0d861ed43ac84a28e2b130459146a7843204ac8f591be8cb3054410c86588947128c622846d05d6183232cc7150a7d195632c86a70ca91c5638a87cd04da4b029eec823104215a28cac63d0cad3a467489194a7b7276416f8b82a7634ec44eb53d58016097a99bc6d327a94c1e0598e3a936b0e8c33786150d2116c61b693068b0b16142f285b104c24cdc4d989b4a7b3102c9dd53d79b860ac405080f8a73b039c1044a418dae186c27d8a40a53b14d49ce51fb8a020ed48fd91888b6316142f285b1136715342d7808b096e15fc7bc840901be0fca2d8c9b30b0a023c2d886b70afe4a729bbc21f07664dda9eac5010a6d4f1604580fc963f2c6c58c9263163d4f0627d84ff15754efe27d84fd177d4e769ce93a89c8b084c29c87cb01661c64722539981420ac22d6d1f924c516162d685850d6e16bc2e98b85272702349e04b85970a0b5c1708b34970b2e1416d8b2498f731ec30d8c348f2f48ec3cb9262a7232e349318b909a5708640a893988b5b4e442c285ad1a5617949c98a46a72316bc9c85225a44a06e29c8c5ad097616142d6857f1a5617949c892d109ca419430a86d10772085c3fe93c4a5e3054c91c49d38c2a187c16745ad9a5617942d693bf13a60b5c539845d14e1274e69585ad148e16c49df8585011a0a6c1a683b9263116b669585850bca274c2d6857f279e4bc29e0c0fd1cd64f049e9c00b002a088c06853cf811a12d49e4cda5052d4bc62d686c30d6e15f4334834d278e086416b86d3278614048f887d50eea0ee41e449d39a564bc416b8c1718020ee410b89d327894f1e16b82e116614bc66958585278e16c42bf86b725e14f1e83282d704321b4c9e1850123e21f543ba93c587720da48c453c385c22cb2946d28d25b14f0608080df1cd51e663f787e70f314efe16b8a76a64f0da4993536d81664db2523c2e105ae291a832c2e105ae2cca695c5850bca34ac83293938b6215fc9c8c08d26f94196695906509764dca9c2c3b522e14dce59182db1705453e13d82631d7534ae2c2854d0b5e15fc8a7808d081234ac14b514f8afe15f42d790650bca153435b85dd0d86453c36a91e31fb2085c4f58b1116362c8c5908b1901b619a4283909d069a12d41f08b1d0812054c0338714a6d3185c3fe503586d20d8452b4a41948214da4f5c9eb206941962c286b70b5e15fc83292f1811a4a76204829700ca39aa832c5850afe16bc368854f0a9a453c832822b095e478c1b48217253a16cc16d8b7d256b054c31e861522ad4a761b486d10d0a1afc58e93690c2a4a74978932d256a4a840928dc3039d)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7a4e6cb770ce22dfa2d6c14f0276178c2f08585171a0e9c044836d234e07fc7bc43858b0a1b5c29286cb0d7e1b242ee86c30b5a45bc55d82db157a0db44e6808913aa2adc55c863f278247648b887cd0f921d643eb838522b649d41a349d58112087c36586bf0d921b0c27f91bf0f961c6407c915b0531273655d82df133627544e64abd9542275458b4abb95662ddc4eac4ff074245c245ecb7505b62c522d6c5e30bc216145c683a706da02242d6889d84720a4a2d6c9d50dae4dfc8e187cd21161fbc2d643a7874e15a48d488b6874f22e416d889c82b317942f085850d7e05645c08bc317264ec430d86d906c20e9c5618ba30c7e194c3f9879d0bb62eec9c9926324c24f645e5476788ea18321d3c3610db2186c10883b307921dc43f787670ca505661d38abb1c82087c5c3863f02b20d645218b9682b32e1c2c285e10bc622f45b986d70bca2e2c9c984fb0a6e4fcc3e48b8f0f2a05649c84abb86c2186c1d386d70bca161410f935914b64e4c29f87cd0f921fbc3ca86531c6a18fc4ea8b9f02b22e7252dc21f0dae17944e5863f0ca61fcc3e8929d0a7d272e5ba82df1395295e2dc829a874f1b5c0a783a71c822ad411384ff237e1f343f78a5706b22e1a52bcab50dae178435f86b7271645c45cb83a126de2e2431f86530c1e1a8c9428ce70a310e9e1b0861b0dae0e9c55b863f0ca61fcc3e893c123b10e9e27f83a694730db4487c13b1c8d213627e93848b5b243c9c443a786c24d7a0a7c5ad0bc2053c2c289c725a20e9c55d8a38874f08ac2f0928525a2139453386d90bca297c426884b23861afc2ee83a714b218fc1ac873b14d2143c52e8a63100e45bc52d473b84220eec8c487f527dd0e9e10886d9206a295c097861b07660f243b887730eaa1c6c19583a723160bac52d8191073516b62d68b830bca2f1406d85850bc2053c9ed92d10e762aec562473b842e14ac09592ff174a415c0a88bd502d6143c3868bcd032a1bba2d6c369029e16b439d85850bc24b4455dc5150bb51cee0a785ad0bca161439d9405241e17744ed86d115764edc9dc852b0a0e0b7c5ba8b770c7e19bc8a489b495771b444e789cd25f2141c4da88050eea085c1e4473b829e16b49078e4113b61cec11989ce8e774ee4119c2170db24b8428383b504661dbc35587e7233116b61b48abf0e76053c2f285850bba2e8496884e50a1e16b455e887510e62aec5608ab70db2470c31f880722de2ae2403c52b247619c440345ad8456178494292d10a1e13942f2820d02561b6439b83a10b5a45bc5cc8b7717562eb40a880db0a56065461445ad8d7e468c2d692cd20ba4ffa5d0c585133604ac36c8b8d0c4e2e842728737074245bc4e682df16ed1cde106873707912e362f185e10b0a4f745c682df116d266ea00899a9723143c3514b8d8bc617842c293dd23862b1e16f88b8957f053c81a91cd158e2ad436c82170c364cb42578abe958f47340a290350e76053c2f285e106f22b1c96884e50a1e108c7c786d9210e4f9c5c6840d17212b1e1bc91cd028a40d472083b31f151cee1b486bf029e17842f285dd0e7650045598abd158e266c36c821701b614ac30a822b250a2adc0a8863f0ca61fcc3f581eb0eae4b7c0c8915f15720bac1cd473b8b0a053c84c91af25a2139409585e30bc2415c39d8ba722de05445d98e7f2392475a8d7d05713b74ed44ed516f8bc21afc17993a8a13340d40a291cd0c664fec1bc8f96a10f085c1d982490792078c3b9871b2315415e09582170776142c8c487378ee21dcc388871b26b516b646188c523850e0e0a8863f274d053e2c2814f0bca297c532821f14ce295435f83830b5a29a452e84fb08ba14ec3e4879524c2498c20593bb14c516b610f86d709fa14ec3e587d50fce1dd44da8a5b280a40d49708a568707299436b884b109a470c51c91bf09fe1f543ba838314d216b439b933322e11cde3138a390d7e1adc1d086a314b6413c28c45ada06a295c1d9914087074ccc9c5414f8b5a16140a7838326e517a61af82ce87070e0c56285e5178a2f4436d821917061afc8e092870a7e2ef43e4879524c2498c20593e087070e0c5ea88d711b2470c2f08bd120ae2ec42f482f327fe408c2fbcdc320b917a636d82cf06be17a21c1cbd125fe4e2a0a7c5ad0b0a4d640a78382899b10340cb867122de17dc266438397020e0c56193230bca2f0c29588d311aa470c36c86bf0d6e17745dd8737280a189c7bb86a3175e2f2c272923b0ce21dac3ed87678c7e2e8a39bcbbb0bca2f0c46988d52386085c1b486d90bc22e4c30d812d265a2f1c0ac8bcb084613bc20687370c024a143509271210e438484c8381175d1cde2f28bc317762f2c20685e108460de485e43838bca2f0c06d821706d20e0a2fbc46d05d63e1a1c1c5e5178614ac0958ba302a205ac38687570dde457c0c8819305d640e45d7414fa6b2053c1c185e30bca178418186d7043216141b485f70c1e189c4ea8c450c7e194c3f987d1273e46bc22e91ca8bef0da40d586d70432149434286bf0d6e17743518f7709ca45c48f887cd0f921c443ac8795173a054431f816b22be1f5c2fb810b070a1d9a1c1c14f26b216b481a85e50dae08642c2873727264c649cf87cd0f921fbc3ca83830c1e17fc32991530c7e2e721c1c5e50bc2088c35b8f7707064a1493853938bca) (ReplayFast.packedGroup 6 0x4d8a5d6c22b1757038407f49dd814a2e3a38bc6d90791020619686cb0d7e1b2436185e50baa456c07e8081052e1c5c8ed89dc8e2f1afc36586c90d86456c94a871708112bb65d58afd07462bb25d5d38b0742315a5d4c11702852e862c883f2973f038422a4b9d8db234fa5ccc02f22c51d7617a875c972700bc8b082409723018472f4b8f8b960aca5c6c39d07660ed457949f583de27d2124c15304912e2e1b6829a97130ecc0ac8b73a4f606fa5abc3b525e52c7e10883b302b249ec0da4ac387660ed456d4ac18b92109a55fc6d90c7e201a55ec6cb0d9226fe04d80990411237e5ab89bf08ba26f2196c8df272e0cb49e2822701161afc36586c90d864d9c2f1810101be456c94a8abb881212dc1f9438582ae0e140134ab7842645e246fc32d097a237a542c63d27ed267609e813b01a1237e19688df133a0db45424a5b80ca27768f68408933b179407c8a5b133a2a141a682e513ba278c9bd845d13c1237e46f832c950b023c52b49cda74a1db24cec2e513cd237e2f180891ef2037c12f88d98b720a5a196c32d01f2291c4ce86b717511c5e2dc86b707e239aa32cc1ed25150cb607c82d70659189e2f082af056202949ff453d803a050a266d07b20260ae47f443b1a6020cfa1d3c3690a0645c21a4c45d0a710cb62f2899d01f216149ac832d11fa23ec60591c318060d2460b92d1157213942878ad9182604ac1db80b3081a06f438b87bb247614f45fc86a522de17a446c434998060d2456c83a707620e7c54282ce874f085c2f28c0b08ba1b6c29f87c90f761d8447e88fb23861adc98c835f059e50143138bf91eee133460943498bca302c22e86db042e23f447d91c3076e140c05983e30f961c649b68e3b059e45bc5fc432da6b2267407c85850cb20d2419683b1073e0e9c55c8bdd280a2fda1d3cabd156d0cb646f8369042e1b642c283c90ee21dcc3b687550ed61d841968ab9074e23d447c89cd23850e9e1d38bec939b159c2b285e518121adc4e68bdd17ee189c7bb84cd182127362f0927122de370c9298bdc865b237c2f085e501f216145688ad7156e08ac968928509ca143c2118ad5081a48ec5668abd22de04b41968145056e3df246fcacf157230021a4c0f905c219642c289cd15760ec41cf8349156e2afc93894050476237c8e14abf91ca238c8e143498bba17c455e8abf0a4a085c36c84fb069247c255fcbd7280a2f8a55ecac922de2b3255dc36909f645c24e6c6590bc2179407c85850d7e4f0c56789cd07620e7c5ed940517e527361b4917109ce2ffc04689cd27752ae628a92d08cb303e432c86d906d20edc55c92d109ca1cde095873695730da436c88d91801196636c83690cb203e255bc87710f2470a542d40517f123760f788dc93cb0da482b499d81f226744efc2e5279526769ac80f905ca296c07c8a430bca16144f18827104a470c1b4899d279a2a144ee916f13be0e7c4f24a8586d20ec44f2d33d13c126761b482170db227944ee83b107921dcc38d89e1150a483c4ce4a858a124db24f2c217104a209c8e185e513c61afc35b862722de277c4f0839f07921dcc3b6876b0ec213345c889e494b70b5c07c4a4385ae0b944f44a3988ea3e1a4edd3ab134927562928a8510c127368bb80fc9397140c8e9490f843a4d12353c5cb252d196610c84ff0cb204ac8df86a7058a1f2c0f18719036d23661db812b0a121cda46ad32b0cad2306368820d025622f630a83828fb31fac9f7475d83de07b435f86c30c1a0cd409146598d4e078c32c471f85e64bea32cc12b239d0e9e0a8863f1f590e1e9cf863d19e10cee8af875d0eae1f4438987eb0a7605ac24b865281f30cec26080f8867703e419d83a7070d17de1d99250870f0e1c07c84bb27610e1e07c833b070e0e9e2f285b7011a03f494a93ce870f03e419d85b70d6e1b0c4e38219171a0e1c9ef86691c82188c4ed86d309fa4ef48f84387870e05444e54387867603e41b78e41025a0d3410c85e5253a1b6c98e433b81f2130419d80f9097644ea19dd1e301f216d49cb85e30bc2161435f86b70d86086419d8669074e183c30086230c4a2e1436984fd23e21f2c3f3869725960e5c2fb91908677086407c85e30bca17842c2834d074e0dd431284b506764aa432c88bd280a0b6c29285dd16362c5458b86db01b619040aa871f0fb21dc41c39140917b0b6c55086db0d4d196629a85e516222dd436d8fd90cb116b616d8b7286772c7416d8b7c82b308441d983c8829f1a842ed40f981f212f40a740f982b22f449b993db11b2235c0a780f9158a28e40a785e127b64dcc07c8ac527ae0b3c99c9359250e49c498c839d176103e636d821f011213fc8df833b0f960b3c38c836d01f10cee27f83b3267245c20acc14f0b0a056419d88d311aa4ec489d808906da16b44878ac28b5b17842f184a317460d641b686d9042245bc5d783a107921dc43f793890b3a0a6a19dc159029e0cec1a683590b5a04ec46088bf1396391c45e45ad843e1b5c55b89cb117a13fc8df80890f961c6407cc0f905250e1609a818e867716140a78159043e178c2f285e1070a04ec2d685650ace27341b68e47139618fc52189db0c4e296c19d9301253a3e4424890be939b1614a02821f0dae14942f286bf0d6e177445e863f14862e143138f770d463f6427285370f921e543eb89cd05b6)) (q (ReplayFast.packedGroup 6 0x2ac2f085e522ee06fc58f86d1042e177427282c9095e4a5428f937d19ce019c5ec8a0a837f25fc4cb898d130e39f48b787170a1a1dcc38d812f037d2f6636885290c7a054c0b7870d0e224b7c3b8849f13dd2c7e10b89b113ee1b648b7812902b22c7c3b98191032a1c6c5189387037d2dce4d78a19132a28dc167820d02520efc2868b73093d2afe7238993135a27cc51a8a171cfa127c094850d16e527fe5ec832d0bca17842dc80ab01021afc2ee8cf118ae45dc3438e6700ce00f40658021013617548e18a031d3e2fac2578e350416150c2708abf0da227fc4bf898d257a262a4ffcbfd26a205440a989fe97fb0e8c1dd89a2957f286c4d885091449282e5058c331351289650d8a31144a284455f8a0497d726bc50c8995144627a451b820d0a1a36725ecc0f30b7202045198993135a28d473e836907761c5c3b9871b135a02ac3438a17141a143471d468798ae1afc733803d0196027434347d98fae1f625c8c3231f85296e389821702dd1fe61bc8e9e8f9f1fac9a04689807a12bc71a468781360e6229fca2508ba286a079c5e50b721a1c0bb80f31d3d061e8e5870682ef118c23082df17f903ce34387f90b72020419680f30bae087436b853f0faa1dd40c3836d069a1a2203cc5e50bc61b2c36491e5052e01e40bb939c8d1308842f18689033a479404782968e0f087416f931315862b249c58be0830f315c733803d030e05dc6604689843a0b7c989868925c20e745fd468997b20e8c5f040f38ff21a1c1968a5b0b7202ac2f2834d043a1b5c29f87cf0e0e03cc03382970bc245dc733805d0bae02ac10e86d70a7e1f3c38380f300ce0a5c5c887cd0fde1f2429285dd05be4c4c5f5863f156e1f5c329868914f52fae35f86c90bba2f945f88be7074648545f1840d033a4a945f581cb09c1330655e80ca94b702ac3fc85e50d0e0d3410e86d70a7e1f3c38380f300ce3302079c21d01e63fe406c80d714e528fe10f91ff043e4c4c93489f7074627ba343c5b91d3e16e419685d50d0e023c73382970016296a3d5c45d13191a1e04085e50f5616e419685e122ee175c16487f9147e087c1a682c90d7e4a8484587170ee21fbc3b691710dae14942ee927b0c7e49443eb865300ce1a1c9aa8996a4f727f422e89faa117422c50383a31435422e29a845d14120e8c5124a3f8dae14d41168c57069a14d435f8e6700ce00f4065809b157a48b41cc814d211645c491c8a3ea1172bb422e908a8f571eac93ac5b9011e49428e6c21f239949a698992e1073a28423d5c379065a1eac05f80c7069a178c2f087f90dae16e4040821f0a7e1f343f7925100fa17548fd91d3102a2adc41651fb905e2adc40b51d3804e15a417a813703320cfc30785ff0ca64aac091863f02b627fa8e6d16f26251eae10f87f90dae14fc3e487950a6a0204116834d0bca178419686bf1982019c01e80cb22ee026c55e85d7029a48b43d5898f130a2644931898c998316e40408cc09ff31b5c29f87ab0f9e079c9c64e9f85360a5402c8e5e956f1b5c7fc92b28ff316e4040832d0d961b248e99099156e031c05f8e9f19c2055c04791cd234e0a6400b87f8a2ab2ebc0134e9f865a175c8e9834d010217942dc85b1059e3b7c10e925d18363a7c8eb4edf8a6a28dc50c93af043e3a7e36d91fa956f0cb42eb80810b72474c2d885e5015649a41a68ab7043a3a7c92e8ad918361b4c282915500ce0a6a55bc2cf0bca14d44d78a370db64ebc55b83211dbd49a604085b923a616c416785e51852087492e8ad9183648fc3ea877525c130a629a8a371852087c36d92e10ee61f449d783e2a133426441f51e58d961b245c891e504bd4976231846118cd494e36d9376a3af0b7c6014ad985be2b628e9c08123a629e44ca51d3a3a617948eb832d0bae306c36985e51d3e08642dc80ab0a7e1f3c38380f300ce494614b8e6700ca478e94a8408a3b70e8c5fc51d785be4e8a8aad15507c5306e16f8c1aa3a702042f185b923a6377614d8ddd0529474e19685d7146e179436d82190a6a1afc1a691d3275e286428083e30faa1dd41e483a3141e0b2495051d3869a26bc9c58a36a39f0b3482343878dae0e1a8e6c0bf2492469a8e5c36905be0d8453551c98242120a8e0d1c106be0d844ca51c1859e0da44c351bf85be0d841ac8bd697df0b7c1a78beea35f46bc1b0835913d946be93482cea3470b7c9d051998276469a8c8c13b0681462e71d927b0e2d45e631f83591739359616f93a1264d29b616f8a6c9407280c1b48d64940726541ab8a02a13b1b4c84e516fa2de0ed41dd899ea2df26c41d989f6a29326544d79057146d44ee16f821b0e2e28ec1dd8a7aa1330b7c47e508b934e0eec5124be98c7e2fa2843c1ed0a8941ee16f88faa06b20e441d91c29fb330a48b88a329f5b0b7c4284f8f83da147c2a24f7d841a04a498d4d9d869a175c5018a3702a20eec8c487730e36367471d8195141e413c5174f778e3606f273fc2df14ed39ae16f8c1694f30b7c53c4e479c8e0b7c5618bdc9c8f27cc1d989ac9c6b336462b80cb1a7f057c55e4cf18022007c0654cc19cce315e0058cc0985328cc51b8505135d0206046808097ff04dc0e74bdb8b0e15c492e4bcb81b60b52429c35910a52bd69c58af4924b0d5c4924bc580a60d0a5d9c50525192ec60ce92fd072d2ebe36586c90232) (ReplayFast.packedGroup 6 0x61c196824915b208542ea836905be1794568852b10ee21e456d86d90bba1c0c56683a30e2e27345654249865a02040c38019042e26bc1b485e5134e14ac4d886d51032206c2ea85dd0e06268c5fe87170eda4b7c31f89a0846f452c78e80eb1d85006634389e500320924343836905be1b645f08ac302b21dc43b987110e3608dc0758f7c80330924343818700aa0cb42fb820d0bca0da416f83bb23121db43aa874b003223ac2f58e670e12239a3aac5e511da006c1dd85eb1cce23a4384c06701621c223a5c7610baa1794165829d0e0649545fa874b17e517de2ea82df0bee1d523aec15114f51d562f28c0d180a1d2e058845f1e5517de48088ff07421c0c5fd42498d0e2794124432b84760b2a124c0810e9645bc8e08687041a178c2f08841108627dc36c8717025209243b8877314561d5438d875d0ad218cc30d832b0bee0bac51c8a308ebb1754196474b8d0e27943a547038bc6178435f86b70e0615a23a5c32d0baa1a1c10681870bc617840408841108615a43a5870f14091d2e35f86b707422844381d04f05e63e3c1cb444f8bca0ad42ee82cb0bd6175411d90e91e56404c0898571046200d450f90dd0e521cc439683cf012a1c0c3a580b705d2103c21a80db06d24624868877307a61e748e1844f0be24c52343c0810bca0efc34387ab0eba06fa3d5c45f23ad1d7602a83bb1e5602c48eb46878102280c040914885ab0ad42ee82cb0bd60a74874901305aa092c5ed43bf94460b7c60541bf983628da0c3c5e5010206fc3ae81871cfe02042f281bf0eba061c7358ad505be279456b4187810217940df875d077e05dc0c343bf843e0b3c53c8ad91836141436983bf02520d7c34380ef244d1d763ae8a33132628d44f289ac8ebb470410f875d12fe261c4cb898f25c21dcc3e887ab247d1d768b786db07921dcc3e88a0b264e14fc3ae89da941730a416741bf837e2afc73f81bf157e2b542f28a25065a020402a8a0b042a035c1b482df15ae2fdc60483bb032614ac8c4877303d605445f64abf865a020402a8a25037e282c2f286d7043e2afc07982df147629bc539850520d211841f14abf944a0cb40408055037e282c2f2836905be2c7c9c58acd15a20e8c55f4b1f95b62fec60683a1157f11849934a0b8bca178c2f086bf059617ac2ea823b1d3e0d3455f86d9159215a48278e7f15aa085416f8a0b15ae300460880eb077614340ed4ad585be306255fc6d7043e05dc55f87af07c61f543ba913a957f2adc53d82df27162b2a53dc2df17e106fe51285e5010217740df8a7b13260da45694a7b837e28942f2808114f625fc4cb8a03271529ee53d8bfd06d24c9c9c589da94f728444d883a10a7e4c9a0dfca25065a17942f185e100aa020435f82cb0bd6175411d8a0314f628044c98a35135a0eec0df4a7b94f625fc40b8997131e26343d783bb0ad21174873904f0a3929ee52d938b13b62adc4d04a5b8a7e2adc5024a258bca02044608a2515b2306c52d8a7b24ba48fa53dc2df20d22fe252dc08111822b6460d850520f6426419685e50bc6178402a86bf0baa05dc8eb85690162413c28e8f52944b020451b89af0776280c7ec49a9856620e64ee8015003a028410484af02bd1ffe28592008ebb1b443ff470f8c7e0d6c5ce859d037f05441ad9351248a4b720ccc3eb0959015693a805481e70b7c53d405580aa1afc0df85e5065a03cc2eb82250bc616e40558e9f069a06641648911254207148f2829700ce0b7c5388a7b14e629bc1d1870883330cb40df80550d7e17842f2917701e605bc2eb80810bba26244ca8997131e26344c886d90c7e13d416488072542262a02ac32d0bae01520b7c511241501560df80f3044a0cb405f80c70bca178c2f085b901021b2c35f86c90bba0b242ea891122ba4a843fc8e9f09ca07140e6834d23ca0a5c033805501ce26a4257814d02be00940118baf067e183c0cc821502de1c3c38987e70fe61d7416f86d925562fa4329475d983630f436a868c8333066451286d123a6296c3f94199941e28dc1d1936481e703cc04081991cfe264a17acad51071066604080f3065a06fc56488c10bc217948bb80bf018e16e435f85dd157e0b242eb85d525421fe474f834d15a601f456a91c3004e04dc0cc82f5067e17fc271875d0a2e074a56ac2df11e92b4e36c8a21146a280450682170a5618fc1d192df0eda1c5a564c83b05be23e255fc5b924a127fe16f8bdc81af036406b8c088eb70b7c5f647478e8e1d6a460ce6b14651a2601e80ca8d0f04a45c44233959e2b6c1198ac8837f02040df80f30b720cb44ff8687069a3a7a343cc571cce175c03385e50d0e0b7c51d8a7b14e23834539468798ae399c01e80cb0bae026c03385e10d0e17948bb8cd914161a2405586bf0bba0b7c36c854309c212bc0a188c115a62b545678ad1159a18f455ec4ef100d230636c88c1157a2afc4f28c04957f143427b8c14957b085455e845f02563efa460cbe71182303255ecc0518662fca505c2df15ae30646008e0d181127fe196808118ae16e473385d700ce06fc2f28ad923ae306c74f834d05be383460541bf865a175c0df49a98d961b2455e939c837f02044ff91c10bca178407985b901560cb435f86b70bba45dc55f8b73037e085c58f8a0b095e1514164929503da0e649be806717b227944d44a0b8d7e))) (q (q (ReplayFast.packedGroup 6 0x46ca139c28904fe3ad475482731d5909fe41b827f04ca3aea41bc8371d8d0a269a6828904e209f47ee48398b26096a41bc2691d6d1ff62c487f984d236823fac2751ba11f463e88499091e431a3e8d0b5092242ba3d5c7ab1d423a942468ea68f571eac24c848f1db11eae76884911d9d1d6e133875a8f3b010c5d442fb801e0bea3b6c76d20423d8c24890268edb10b47b28499205d0ec616b8b2e82431a8428c812109c6050c1d841218d421464271811702420cfa3afd047200a099c761475da186411c13a8ec28eb7013c3a547558ae21d2e0179161048d1c2611e91548a7f182c8e440818a7e0202383d2ff2666299a1c1c35b07051c0e008801f01a101e634380788d633f142468faa8d2715dc0ee468786d2214a2d8c63f068d14fe2dd86b70d860dbc29f458b8d6e1b0c29fc62b0cd1069681181a52071113e2278439085e433a227d0e1085a43521f0c3e107460eec57843e198c20e84587438b8cde064c912869285ab0c0419f421d811a0a4a0dfc7930f9505de0d1922c81b3162c5e24079924a21a200cc019097a036400c8081065a06fc2f5844f237e17ac22785d702ee1b6456a89ff0eb6185c31f85eb089e27fc2eb8ad50bca177416f821b25c23024600876d0a56056496f8ad700f22fda0bbc5eb089e175c1f082df0bd617940bb844f0bae4c6438383b5073a01e45fd41bf865a00642f5844f01b2175c2f2808111820b3c8eb81bf24ba087428086d307c61f543ba8bef25c1036634385b1065a175c2f28019010217748d7838b01b21b6451a8a21142e280430b83b50a5605644d6807905aa28320acc3b50e12056206cc6d70a4a175c2f285dd043e036403c87550a7e49ec970863f0eda4b7c5048a0681b31b5c2f2916f22821dbc3f391cd0a7e185c06c8696871702042d891af0d0e0cb42eb838b13e51a1e2d8832d0bae179404091af0e9501e611085eb0d7e067495082a900f23a7a2d8c5eb0b6200622fbc4352171113e1b68e9e87c346fc16f821d17ae4d145f043bf8bee4b821c5c9f713da0bd610f934485ab19bc10a42b38d961b242e582b313ba028410442158c7e0d4c17686b10ebe1d940f1d15f03c60e2a079c21d0e05036628285011349015630a84fd22d1006602a832d0032036410a80f30baa0f847d682d481e70f8400c80d9122213948ae832d0baa085416f85d7044a17942f185e100aa020435f82cb065603cc1b482d50042159448088ed11d20acc990845f0c2a2ec486242d586560b2c11285e30bc21b2c35f86c90ad21c7c41c8b8e81e70b7c84c81bf077e475c609856901e61c7c5fc42158032036419685d70bca178c2f080810d7e0b544c68997102e263c40a85d5122245742b484e5132203cc10a898a85ab0f8400c80d90bca17848ae842312220cb42ea82d506d2175c112805501021afc165832b05ea470c9908021106a210c4198837171e18542068bb121790bd616582250bc21b2c35f86c90e3e26a216ac01901b20cb42eb85e50bc6178404086bf213206fc1df883d14321754488915d0ad2139451780f3141e085638f83e081e71b541d1923b240a4b6206cc32d003217942f185e10bae175416a821501e61a1c06c8a790da23eb435f85dd05be086c4278a77274229c42b4850107c61f243ca844d081610342278a74842b0b5410a832d0baa175c00c85e50bc6178402a80810d7e0b7c9d0875d11822b2417a8ad50db20da42b483e118021c7c1658bf702260e8c86e8f2b0e2e10dc3b787e725b11d761f082d5065a179416f93a1042a17542eb85eb0032178c2f0805501021afc165832b0f3a0da46b2939f156e1f3438887ab171e00547338067255a1d741d18be28f571afc38f88e123851e7684c81bf23ae15a4280871f17f2476c70a42d5865a17542eb80190bca178c2f080810d7e0b544c689971326205c4c28995131e205428086d1043e11742b483e30f921e54930926308162644227c73908ea130a16ac2d507c317ac3fc42d5865a17542eb80190bca178c2f0805501021afc2ee82cb06560b549d7836907c240d438f8ad287c30da408986bf0a7e0f842b4871f13ba422c8b884e509d614042708a1487c320d422e883285ab0cb402a80190656085c2ea85d70102098416a83e1042e179435f8a35144240d422783a30e3e28321f0c5d50bae17ac2f29327156e0f8452d83a313f10f8635f871f23f6470a16ac32d06560c0c2f285e30bc21afc2ee9099118206fc1df89e9143215a436980db0a021c7c84e83e3141e0f843e483a30e8a0b523ccd26323f20d2232ac6170caa127a3aac6d9147d1d2e4608edf059d006619685d700311c0e05889ca84934bbc775418785be21e200cc0190492061c53c82df01e61b443a58a6b14e20eec38186170e1314343fe4703a39644ea32ac7f50ca917de3fa9340830f092400c81870bca015419685d514f21a1c29585b91f5a1c0c2fb80f30da21774384470386561c0a3a5c2df14751c2674f834d0e124b7c31f8a6c8e131db489d468785be29ca2fbc2df14dd092600c8081132a265c36885e5131e205440b897f030e0cb473e83bb0baa2634286824913161c0c4c391c126d24b82124c3bb0a561b442ee92d90ff64b7c31f8988846702c461940198102006412485f715b20da416f82328bef26bc4d8899f238245bc24f86d90ee21e643b742498032) (ReplayFast.packedGroup 6 0x1cb412142a39bce16020a4c065154e05242a882a3087610e46c68d17091a39d40be92e70c5312646ab417d8076394c2c08dc90f1605f46e642a38bb21de40028581054517668d984931b190a8e15186291af50a8e2b5852b0a4a28e415142a586520bea151c3fd0926336a0a4caa700ca15442b58149054610ec01b848d07ba1de400286e90b020a946c38d7b1afe133c253847c854701942468065154e052467685510a9e15ac29585271b0e16ac6bf842d054635ec2c08787000a1e443bc841700060f72151d2e70932349a0a4caa700ca15442a7848d14e618a42168149064a0ca415185439c2216ac70c41498292176415a8629085a12342a8854f0a5614942a487290e62126400287a50b022adc55f81cd0a42150c5618acb81d211aa561c0430a46032c66c809f0132026c0a18ca922f50526314842d091a153c0a48ac3019e073424c8abe958712342a8854f1a26342c8c284cf003a120a0a4c48d0aa214ac29280e908d61e7c3d380050e66160424c8ab70ad600ec6ff8303064a052469d4a73887603bc53942a58a56149c15242a39a260a8c6744abf9a9216ac6a942a38546342a55bcd1319d24b9c6844aab8a5614942678e65085a28e651c8776954f0194555848d0c5210e45534aab8af2364a553c43b085a153c2bc8d1b1d0a39942d58e7a9517027c013423583922ea20b9c1830c4d01960b980651ac208d4724843b087210b46908e8b1cd217142d5848f1d0108d6200840319c63a3c1fa82351cae1e2c2bf80510df647b40228d971a420a04076802a94f717148c24a798132027c39e417394f605cc747879f000a160472b8a7907ea39220b9ca8b19c614ac29281730f0e1e8c078846682e72a2c6718a791c9214ac2948172951729e47248a8b080a3a3a545ca7b0f3e001453c8e490b020fe472b45818a5614a42c04a7b8a4a14ac2324a7994f246cc6cb4a798a56149451c4a7594720f721f2c7a108c90a9604a841682e70fdc0b942358a52100c1fa8ce325de395a0b9ce5700a20f92032c0651b363922032c52b0a52365c2bb817319c6019472b805107ca00143bc8777087610e42168d211d1639a402181cd013e09e411a40659b2e05cc671806501e229ca032cd9702e6338c1528dbb00ca0f5411c803b0aee10ec21c842d1a423a2c7348043039a027c08691f5004e133c15a82c9022a3a047138dd3012637b2539c52b0a4a29ca0b9cd970a5614940b98d21087603bc539d1b30efa119a0b9cd970c5200fc6578523087210b47458e69039a04342e2809f22ee134c06580e101ee05cc9f44a3b88d61cb63d1872c8c5314ac2928a3a854b15dc133804f01e21d6c082918106060ad416184391a420524745402b805601ba11ac02f01a2032c15a80e922c5042e11a82a48213087c9bc41078212041c08591828c47188c31485e694df17449184a6d815230722c2c58522a1040e007810294d7004400f80cc94b7450c12f4a3f947e0ca41898f82947f3d8c18a8ff48c0f181c30186cc947746cc51cc4650efb1e8c3be4a378bfa17ec3664a2f8cda13c43464a2599260e8c62e4a0f8c8a190c2b44a0d8dc2477c32186230cd1282e37285ee941302ac0e746758dba19d4366867722e5281e2f286dd04464862502cdfb19f610ec6f94a0381c2485c8f0447b88f6138a4ffc5950d9927e630d89f8935f26bc8878e8693f30b3c30f8b7093db098c13b904a93d317fc23e49af935e44524eec4f10c2a2d324edc1f103f203149628bff027e4b1a4e6c5a70b5e034a4d4c5b70dc217ba004c0090481269e1d18aa6934702a46db92b1004d26265b58b6f09f22ab2429c4ff13111fde113813b0336073a3cec4e70fed1c7e15491aa8c4f07343ce458b8cee4dc223cc35b27050bee0178de4857f19f438f415b8cee4eea02dc15b08f1015e02d80568513268c1aa8367189104464298367022102062eb828901020cb4203858a824310fc21c8f1c82230d9454540818bae0a240458081134e0a2420185d30c4e0204041808b0bca178c2f0834d0d7e1adc35184e5065a12ec25a811120ba048428992c5026e11fc07c93c7057e45c2090c6bf0d6e1a8c20181210a32331c267801d028603e415f89a882230cb425a86b70d7e1a8c0408289010601dc04586cb0d9203d407b82fb022207145d7929e85f7020c03b808b01ee034417d8d3e93972aa41d08b508b931724211499599fe0cfa4c8c05910710b1e2198f48857f26541638991057e3bfc2468f02858f0b1c15e8f13091a3c52036c577007601b24d4d0ef13523dac2488f98935b3bf42168efa932b26b44ca49afa27e123c7e649ad857a0b1c78849a9891a12647cf41118d961b2419f811106f64fac25a81c3253d269e315837a934b12ec1bd498ba702331c00e91a523b92616206846f1f6d1c9e4c589850502099c83545938b260962152c5bf0e4e0a923a5c57100a21d2a4d1cb5f06b22d224d0ca4506d22c8a4cbcb4b06b22db220cc097083126567f182bf1ded024e1c0809293233fbc7f1848d1fd5262e75c8eb304d23b6a144c28901f926262738aaa930b40ec13a8fda8513175c4fa86590bca0cb42da9295096a10241448ba08feb0b343fa45b38b66453c9a349258ae640f2460c2791725214e526836916bd20f60278f72906f3e347cb848d1f250a2636586c91d12132213fc5492482)) (q (ReplayFast.packedGroup 6 0x324c71b8dc924e212046e28e0b18ba0e046ef41b7800605247428439087a390c8f78d1a8127010400180650a5212ec25e81b718de2a1c1b4840b012506de37280410a8a08948e884bd0976000c032852908160b745148b070a123a142dc81b685bb149c294861505462a4c16e8a988817125c0be84011d090f9602080650a56149c294852518fa31fc1528c810c2a320c36f82dd8cee1a8a152c5290a4a14ac25d8c7e85470da40494235891a100471e417d8932125c71e40938d5e07840f486a911a901ae070845880830104001814900ca024c26782350b7216d41d683df23c214a4292806b181e289c16e8b6480d7133c1d684d109ca14a42a084bd0a1e144415282a3036e18545b48a9900d60dac0be41b783ca07840f48529160e2a5c5b3812b016206dc035920c87bf14ac294852518fe12ec2878c810c2a320a11ace7b046a100c2468e42846b0eb411a8408875b0fd41fd8e43091a39ea049c0410a52149c0328525191612ec6468615191e186463584e50816000c0a483ad07ea0fec72185d7021a10ec04943ad8a52149c2958c7d101e028c15ec5c508510a96515861514510a8e1eb852b0a4614a4631894718e22bdc20f86150c3e31bc6168a0f097e2a1c09582a30bce116410286cc85470784294860d05d60bcc3b18c528083171402084230852028c14fc3eb101d08be053842882fb1abc0f081e90d524562020c4af0082108403281490006171411784d1099e12642468d531cf632ac1eb85230a4a0a7c689843b129a05f214fc1cd0086148406580e1096e0fac0a2808108b1010603285c5045e133c8bb804108761052117c4af045d0946006853c846b47cc2008e7b0922356a117c4d10b8a000c0a48065096e12d411a84d309a2133c1eb86a90a5214941f5880f03fe12b4324864b237215a4008822f047a25d4409886511ea247c1ef839b0c3218443f28dc51c5624e41289167053e1c9211ac0030292109c00683df1c86329c1eb852b0a4614944ac817da2b605ce2c686490ad10106295852518ca143c2588c690c2a319a001c041000505be2f3845308b2027c0728026812f17142b44041829201948f692951b36010401483f502e605bc2488497012d05ce6748cb11a1233b415182a4812f0fd40a491ed001a010494a852b0a4a025c3968cbd1af603b42c084670f461e1a0b7c529196e349c6a2828101da367a04bc72d19da361c6c6843114f635fa001c09700ca0af40b9843b087208d424c856d000605bc04f848d0b8a0ad40be85ab0a862afc6c38043039a0c9406580e90ad505f66c687a502fa0ff466d4235800605bc2e28d17082a133c8c2800d003a028c0538c9f0a4611fc24c84ab19d208240bf823482e70194001816f0b8a05cc01d80370a56149467684650f421dec2ec848d0b56361a0b9c0650ada14ac2928a74800715b42958525085a29d4216852b0a4e1494001841707ca1e3a0b7c56d02e6342c21d803702de1df41ee417389260ad40558d7f0f4a123424c8172857b01942b681490a460eb421d8439085a024c15e8e61195210742af85c30b8212342358e5d09321a7c6a486cd0952434a235c55f091a397424c8d49039a189c86984b30a41107665485230bb61b74708841d08d6181c2468e5c88d737242648dc6883b14ac20e85e50bc6372462282b91b8d10762ed86dd0b3a17ba15ec52307ae17148bb85db0bca1b742358011008612340038675057a16ac3038d8d0ad216540be42bd8932354a049c5231a16327c68b85c50bb61b7434c8d01057a024c20e86cd0d4e33d4264c2b901f110763018414857b1b7464f85230bc61b342ca864b057a11640519185082b123468942bd8a5614a429284230a1e31fa049c3d7237215a467a801f047a46146768cf91a2600ec15e8092875b01942958525075a11942b6852b0a4e1e7c3d080050dd21dec2c083dd0eee12640148003006e124c2468417082a05cc20e846ba3ea027c8bb8a070199107668483fd196105ce6858e611cba33440b98d48882b157c2e28e5d1c9a4b9c6a443ad80ca052429585270a4a176c2de855f0b8a11943cf80050dd2160420a84991c9a352424692e71cb905be295852501de11aa04bc0971a0e1cb46bb409780ca15b404b82b51aee382c192827b0f4a090c3c88cca812f16740a4806502de0eb42ed86dd012e202429585270a4a45dc0ad8c84812f14ac29280cf01d211ac3cf87a70dd21ccc6e48dc5012e38bc8fa803d0086332c6bb82a51a81025e2958527012e16fc20e43ad8a56149c29285bd0b8617142e38e2f1b8a025c20e878f0f0a1e842c08e2b075a2b2c06743ad88ae056c1d644578a56149c294852519160fac64243ad8a56149470592a108ae0fac5e18c89075a316222bc5290a4a31745e383ad192505be0a480650a56149c2948a390b7a155c2e185c10b8a171c7178dc5012e10743c787850b0238ac22b920f02de12bc25d8c8f0c2a323222bc0cf0992115c25783f2947314ac29385290bb6483c06792d1095e143c63e810d0bca115a3d2c52b0a4a03c451d86ea85f7005c0a141498afe01940a482fa8e5b14ac2928a1f01de28ea17dc2fb1c1515ae295852504f60b04396846a85f735dc19282fb199615e4721856b04f60b0412187918e5200142c083fd1c550bee07885791c8635dc17d87310f4a14ac292846a8e5b) (ReplayFast.packedGroup 6 0x18042ff81b704661b8c36f80650d5e149c0f086a90a52323c64683d1054214a4293835918990f46293852907760e8c581908f18b50a7e348924b0e2d08ce29281b70a4e052c35a86b7000617fc2948065191506de1e8829f02961acc35b80030bfe06dc9648fc909be07b40fc845903c21aa429485250d360fac9038c93160a3174513850904650f4614f814b0d661adc00185ff036e137c0fc84590a5214941f58c6c853f1b940a541b78296000c34e86ad03c21aa42948525036e0a7c2908c930c1e1b846488633057e289423588050eea1c5c1ac8c4e853f15040a541b78296000c2ff86b70d6a01961f5806508b1052e2f281b7029615140f8845907f617ba0a5c14b0d42000a0a5c52907a20a7c0db8527191e4964584814b0006183c35781e103d21aa425e8a99083f04ac1b493a687a3000c0a5864f075a18bc2fd81b7053e10a492c83d1083e141c2f292590d5e1aa4294916b15de2ba423ac9b508cf0d6440087ef27dd0f46001814b0c9e0eb431785fb0bfe17f42f88e590c660c0c29385230a5217943668cab1946043c1e887a90ea60bbc1d78ca488a30d6439d44298006052c32783ad0c5e157c22891ed001a0fd4214823488a3149c14f852918d6000c0a5864f075a18bc2fd85fd0a4617943668205194e024c086843b193d107e2948af6836f052c327829f0006149c2948525191606dc20f8451160a4c7c232c5fd0bfe3f22228c5290a4a324c291850b195a179451b931e883f0a7c0db814b0c9e000c99085210c6614942948523057e179451b8a25194906de14f80030d42149c2928529191619dc4b289670a4606dc20f8c6d08a22c142848e1f08ce4b2423244679c3e149c2928529191619dc24084d9072e11961d08c5c88a319dc2be819f22a617fc93985690bce074c0f881f313fe11620dbd3810bfe06da211c1a90d060e5a0a5c14b0a4a0a7c2948423152a130473c4423853e052c73c85270a4a14a4645800308a22c142118c3b025a119c649915324e6328423244678a52052c292829f000639e42118c3b076a1a140a5829f000639e421183ad0c6e17942918ca5146d108e294852512ca259c30786ad03c21aa4316862b0c4a324c2f3842308cd11ae348850718d9119e6278c6d06ae141c69683c8884714a42928c9312ca259c2938c8b144a0ee45e3842319cd1196294852512ca259c2938c8b0a4619dc31186cd189e19741a88d3488a304ac0d581610a5214944b289670a4e322c356852303ca07843548451192619dc311862b187605141af8ca11a6a1974366414b853e052c0014457972a4b4a228c60f0839108e1558a0f22d5052e25e85270a5212ec6468a9724b231bc58385090256108c28785451aae07b4939814a884714a45838a970c1e1ab40f281e10d52325420ec3bb08150a7e20e829f095e149c29284b5192d0a7e2928527053e107425780e1145a12dc001860f0d5e149c0f081e90d52149454d8c5106b603c48ab441d853e179420e84a90bca0a7c20e86470d7a08142918003146e07e499084de883b08140ff85230d9a0fac25684d708a5105e0f781ce882b15542b3862e8817142c5ca87fe87cb15ec317409787ae15f404b43ad8afa000a0a4c1a3004d01060fc845109c5000e29585270a52149402081490006322c64283ad094e08d21d6c041029214ac2938525000632142948c8b08ae05be22984550d8601960ff84ac80070104001806502de0f941d6845308aa1afc0fc84e287cb05bc02083e508a617940b743e5800601941fd83f507fa390c66f857309262aac74242a38cee138a0dbc4db09ba1afc620416f8292019429585290a4a31fc0b78c890c2a12d4643417d835248da0b7c14900060104292852b02b62c042948c7f096e14a4292852b18fe2a4409584b50546321a0a4c4bb095e000c03285270a5212f40a48c8d15261854647920f160604ac1514149895e0104032852902de05240db416f8dbe05f20a4c04102de052416e83df9c5e10e473042dd885a10bc71e41498082000c0a483e482df12f425780410006052403283df02de0b741f2ce930802346c2188e6485bb01040018e4307f608d62f28452836f31bc30a8c7082fb143c843858a82df10e4246843b085a12647308d0b1a92189c72e41178cf619fc2b440938bca1cf2020c093095e01040018065022e3a140b784931c8505be0208003022e3a140a4806523da125c0238d5a822f10040a483d70126045c0208065036e05bc11a852b0a4a31942938c7308422534049804107ae05240328523094e11dc26c84750bce05f424984591aae32b468b81f101c2461c9498cda82df14ac2928c650a4e31cc4a68235094e11dc23a816f02fa124c0218d56846b12342498e74836f01940a483d70082024c08b852b0a4a31942938c73083e329c71e8525129a05cc2938c730a46382c3458c790cee456a08bc09300ca148c08b8439087a06dc2008ca7021a08d425484d722b508d62448e36836f10046834117880201040328e3d0876345c24680650082024c0a48e75022e010c31441178b8a45dc08683d70a4a129c23b847502de372411c88f51b9a0b346d9409380820f5c00180650a4e14a429283e5012631b464589650842102c0db840105ba08d46ab8e3d1cea10ec08b8d1700860fb401342dd8a4a14a421c843d0a12141c2448d07160a))))) (q (q (q (ReplayFast.packedGroup 6 0x123424784bd095e25a4237896f0b16457431781431f85218e2468f5690c311bc25789688c130f5c1ec860890b70edc72240e187aa0f5c07048598dae2182429c3d707b21f5c96f866d11ca05f4479484d86ce4e2a41bc63f1241209e294852712c51ece1eb83d90f65208e93188fc8c4718fc23c86230ca5207e0be8942903b18fc49448178c7e21fa098c5df026117e67d6881688b713ac280894a821f17e408740e181c2116a409c43521c5202e012801b0042004c2354741881a202a177c57725b5043e087838105de1d048c74809833a0e4a39dc17d0a3d144e289873a900b15dc122441b8a22032a0b1c4c5083505362b285530ac2156c1ea83d9029a058c256885e8f9f13a43cb42a387ae0f64151479989de1e623e0c3d508a51ef61ea83d704691e962728c3289f313e43d288988b17143c3d145818b1616023d9c86302fa215a3d4c6d70a6d1e9e1eb896112e625e496189528f4b25e427689728f470f5c1ec8cd48f3f118c22f895a89f31e7c27c850512d91e7e44884eb111d1e6e28584fd11211e467ad80eb1db91e3e48880ca8a2314443bc41ef83ee07bc0e947878f0e0b9c16d88268f0f207c16f88a08f0b16d4204477d92224b440c3c18710351de60cf8c5e8eef141c27789728ec71d8c41182d7104d1d8e1728ac6866740e433c83330d451d86110813b03a51d4e336916d0da218543dd92668e7b18f41b492bf1c12194a371c6e316b9144e1dd85128e77144c5c68c2a8e5b0e8c02a47258e4a0c942c047258e4a3dbc1878f5c8e4b0c341938ffa8e17214c4c446a78d4e26f2382c9c10def0b7c59846e7839e067499f46e395524e2c5b046af8dba1bfa356d10b1f86123c89a460387464b622f3c5e726a6180a2d6c2e10b59107651f841c8d5317042e186cc8d4f0b7c596469f85be2cd234ed38b13311a6e40e82df113d1a664df939c8d170c2433fc9b705be2c9a33dc57d0bfe18da33bcb2115424e2c592467586be213201bc43b006e0f7232ecbc124b6287a32bc03f0302051a324c6e1034d02de04a80b68c8f191c7ea826f2049191e13d826320b118ae315827b04c64182315d02d04de3f5a314c2e705b62782313c0e101ba109a2b9c5730ade4332311c5f505dd00062b780008c3f430c21d8f208c333bcc21d90048c2300dc2b785892545180e2f38fd104de40222fbc32d0bb61b742f745e784f627b22ecc0bf04a116fe1ac89b88b7b1ad436185ee8b5717945d0459581c2024a20ec41d204d164e267853e8b170c4c19283291f0116062c083110646424a2c0cfa306163e222b5c30313f1153e879849921a9150e0c983af0375076e27c81da8a7b0a049ae4523a622073a289cb8d15bd132e166870a889b14c493243018c0a0c020efc40d0ce2065c91d84cb0f82077c3cd844c89bb4a0c1cb867d0c6d136611181d289af054439144d399920132268c4e9081a132e1f1927d0995132613882750cad12fe33e93f081e7118c07944b19a5238946cc44ab8b26467c2f743a98a9a4bda0f1c3a903c512a63e8883688e3274c63d446b90b62164013446588ca45948154465886210ec80e44298ac615542ed441f883e3c6478e842d1e35107e20f90ad086242aa20fc43b0bed105620a8338883b28fc84b83111f5d0ffe2b7892487cf282415643df87860cbc17c43d1842e086c4c941dd9b1e2edc0ee84011c7d07761ef81dd07fe39ba0eec3e719ba15dc1e8827903b90ffe2978533085a0ffa1f3c57700760f7c1e8852f0a660f9c6a582450e621dfc1ee917d1aa90f9e29983df0a5e0f9c1ffd17d1cc50f9e73783ff1caa15dc01d83d1085a111c1ee81dd0ef2098400283e71b6a016490943df87be337420e8e3f1bb21014242441d87be337468c841d1d1a345473b848f080e02e220ec499091a1c146ac43df9a3200d41e8827901d633dc731809507be107405b43df87be1bda20ec4311cdd0f7e2988533009e014423843d1858238821d6c6a11e5d0d4e3698cea8247068c09142dd8ae20a04375925b0dcd078e1a982ed0c7e19bc3e787570ec2078a152c4f10f8d07a6941819d2336074c0218a9e83cb1ef43d941e1844603140ea41a7a38617ba0a5c21323f9000e29580030296149c0d38529095e31f20dbc9db232d000e0f482a5034e052c00181b7241e49640cf84650d661384317854f22ee495a0dbc1e9034e052c00181b70dbe19dc2a281ed09be17fc257898a836f069c0a580030c1e1ab429581e503c21aa429481b6854b069c0a584b1054907a60d3814b0006183c356852b03ca078435485290a22143c0dbc4af097a320c57f841d151d069e292852b029606dc58081e9000505260d38148854300f454541e98a5214942958c7f0c1e1abc0f081e90d5212d425b8c87083e2a420dbc52b0a4a052c2938c85036e144c64484e50a5231fc001860f0d5e1ab435484b5096e321c548868d10021fbc329835b189506de0db83ad1d26000c0db87df03ad06de001814b0a56149c2928c8508ca067c1d6895b12b214a463f852305ba0a8432581d503e612d48e181b7165618ba16ec003029614ac2938525190a11940cf83ad0a5614940a5895b12b2149c642800318ca0b74150855722ee0f7a150c117012e1382119c59d22f106de37086dd0c5d052e001814b0cbe06dc36e931e80cb019426141b782961adc35a80030c1e) (q (ReplayFast.packedGroup 6 0x252c02a89dd0ea6050c259894881e703841d7866f00f206ac0a5851f05ca15942a9862f08361b441e983d707b21854898913d22261a4421a848f1eee200a070c0790356052c28f82e5083620744a989730ce2079c4bc86d710b227543e485dd0f7648ec4b080e101e5079e4b981ab004a004c1ec84bd028621b40958e73037312bc4b5414b83ce19bc0a583a100f20b9420d81b9097a21b2172c5090a16254a0f3c14b00f2106c1eb83d906d6079c35e86c309c6136c27282e5075641721b5c3d707b21acc2a084da83cf052c1eb83d903ce317c27186bf05ca139403c841b06d60eae05580e10db2084471d8c330e3620744b089010a56177c3ed436ba53203f2172c1ab0aca154c03c862f083600841e9801307aa0f5c06582e50f7a0dac42188350c2a3d1c87c8435087644aa1b5c7bd016213940c985650aa601e4317841b07424b4c38d880307ae0f4c1ea83d91392258422f8f471ea2123479c42e5832601e420d802500360084009895310661b441d78615041e102c25e846a83cf052c0f6854503ce07ec29784d50d9a00643c341e787aa0f640fb84ad03f607e40a5852f00f2106c9688e5109ca135405586cd0bba079c36c82111c764af438d881d12d614a43ed41e780f2106c4a989490da218542948a84829706ac03c852110ca317c35e866b01e60f540fb83d9095a128c26140f38742064c03c841b00aa03cc4bc883b0a121b4430a845681e7064c36b821301e62ecc42140558836253c4a9821300a901e620d80790f4613940f3814b07560dac17243ab815608441d083672315052e0f382e500f21e8c27282a30322162c20d84d701561b641d0814b075622c226bc2e500f20dae82e82a283cf0b9403c87a309ca0a8c0fc83d922a6162c20d8891110e0dac0f388710757023432c436b87aa0f5c22e84551115079e36b85370f9a1f543f786d7102e0644251884704320eac1b581e70ca64c743078491107d128e0fc921c8757149426b887e85cb0eac1ec807922a6206c17285d710e90eae1d5883305ca175c46443ab80f20a8c0fc858b07aa0f5c1d584550f3e20ec22e88348757106c36c80790f46139415181910b1615942a985610ab608441d083ab024a3db441d82e50bae128a1d5c3a1004201e400983d922a6032c3d184e5054606442c58565075618ec41d9171069a4c841a0463b87a60f6405891bc8757106c2b285530c6a0eac48680f310550eae1b0925327ca20ea1c6c4af129108a6257895483bf0f4c1eb83d921fe4434206846f12a905361e983d707b243fc896848f1f7101e61d581df0dbe0f541eb920f029a15148e881f1045211541c680791116206c277840d08be449a03cc3a109ee106c2b285530ac2156c03c81b910be182442e41b98db206e21c6c41b0db2009400d80210026221c23584f3074206e61b48736829b077c90783ab083613940a688870f7a251447485df01b6065c3388527004a006c01080130db208441d0838d129212cc48b881108d5053627281df241e0eac0a688790f7a23b491d87c50e3a4c1c2eb88b8829b13940ef920f0756106c0a688170f7a222c2ef86d9100d053627281df0756065c293841b0db208441d087bd00f20e344aa923b0bbe036c3e288070e461c743ba863b03721c5c25e814c871b1b640cb86710a4e18f43e387c50ed61d943ed82d1071901e61d0821108361b640cb84b300f20f243b9871b0ed606e491d812b10b90eb679c88631ea10eae0ef85d711a21ef44ab83d507ae483c44783ab12964fb428480b3075a3d1c1e983d91e4a123479641df83be208c2eb88d090470b5c47941df83be139c8ec87c90f7621a491d87bd104521a6273841b122e0d648b885d7073e2322411c41b12320d642eb9171073e23320efc94f08361b643de895b03be177c47c474188de4e522a1c45d0f9d13a631f891c898f131c48b41df8a8613a422e81de8a87106c41b8abc8837150c84c841b12ee254427d83d507ae0f648f0895d08ba1d044b7817d22a624fc4be86d3266e1f2c3f386028e83106c4bb895107aa42648f0895d08ba13ec8ec87c90f2a208a2a1d09912a2106c4bb83d507ae150c28c896f23c24b0c4ae454387ae0f640be893f0a86106c4bb8895042642644a884fb07aa47844ae845d2376490a2a1c9510a8615842a985650ab6225405985d723d5150e20d8977112a084c84c895109f60f541eb83d912fa14849c787c90f9647843dd871912ba1d044b7817d18be24fc0f681f90a8602ac07f486587ae0f64271873f09b520fe1e983d9220a126489a441b88362542390c3d507ae0f647db8fbd088e3eca20dc7bd12ba15942a983d707b2106c968883f095e25a43908511241e25bc317840d08de4494897843b10c312647a581cd1f6d1c862578969097a21a43de895d004a004c1eb83d9112a050c09587210b1626144b74721897a21a444a820d08364b441eb83d912fa147c0be893f075e064c390483f87ae0f6441f896f02fa162c288893f12fa22541d7819304221c823ffc4b302851c863de895d11fa036c29584bd095e21a44b487210ffd20fe3de895d07a60f5c1ec840d10c243f220dc7bd12ba20fc22f802100260f5c1ec889f10ca4494206843512de106c7a8489f8f7a257441f845f00420f4c00983d721f610344b78511112a032c0588f3890cb159401285530026) (ReplayFast.packedGroup 6 0x18bc1ec83d7037244bc03c81df129611bc1c641df8aca154c31783d703720f6489784870a2e079a0ddc63f03c906e603c841b024f18544a940e180f201541eb83d901a305f4496407980aa106c2b280250aa60f4c00983d507ae0f6403c87bd01a218bc09380e102fa14444a189310c2a43e42168467097a123c0a18fba81c301e42b2855301a218bc070812703be106c1eb83d90a3e06ec0dc843b03d244bc1148f4e83d30f5c1ec848d10c106e61e983d707b243f4881861512e611bc0dc41bb81a201e42b285530c5e038409381df0a3e1ef402a841b0ac20f4c1ea83d707b210b421881bb0c2a3d0487c85db039a255c15a80c505921db486b8faf0826104441a908505ce0ed415392d483bf00841e9801307ae464c0f392d1122210b40658f3c824f034407085650aa618bc03c87bd00aa106c1e983d707b2077c0be85170f4e079c30a842d2225034603c87bd00aa0f5c1ec812701a2077c0be836b0a31077e49d845d1261053621d81e881a3049c03c856507ae0f640a681df087603447a5932103d312347a740d1a41e03420efc3d707a605341ec90fd241e049c2b2802500264c84881849107563e920a6c079241e162c09387bd0aca00941e9801307aa0f642168431068e3cd479d9321088e3d044ab849108de3b8c3ff8954824f049c03c802107a6004c1eb9193029a483c96880cb1e9a10b479e414d8f4601e41e983d72326049c36e87bd00aa1e7c1d6845d1262255c41a814d085a3cf40ef84b70bae4fb40ce822303d20ccc26c414d8f4601e43de83ad08ba255c02a8931024e00942a9801307ae0f64896814d03ce11bc1e582e512a90eb63de87a3024e01540128553002624ec4b6895b08ea18240a681e712ce0f2c172c4b72506050a093c4e509f613bc09387a312d908a624781cd1f75079e1e983d707b243fc896848d226101e603c85650aa60f4c1eb83d921f644940f3848722564c9489341e787a60f5c1ec90fb091a4492059c3d7225501e602a841b0aca00942a983d300260f5c1ec8079016605f42c585110c5e250c30a910b226a123c1d58fc2816701e43de841b0aca154c059862f037618540f38021002608a4968878e84530f4c1ec851f039a1ab20f3c3d3075a0b920ddc973081a2582059c05500f21ef40f38565037614541a382290bae4c84206888f016623421a3c51501a3008400985d701a108a63de8515111615942eb9321119a02ce05982e483cf24dc20689308377049c010801325a22444065840b0cf21b943de86a30376103423782288377175c01085610562115a093c4e50a121df203cc07909ca079c3d180e080f3015420d83d707b201e40be893b0dae14dc3e58719024e454c15188830322084c1a3843524fe06ec3f88857091e126425b8933078a1eda1a3c3d900aa454c20d86d70a6e1f2c3c985d707b20f5c0be8883118a02cc2214127883601541ec83d700f205f449d86d70a6e1f2c3f38865128619ac30a868c80f31ef4093805508ea0d1c498895700f2146428b836ba4e200842b085d7056101e620d86d70aca154c1e9836b0c5e258430a866d00f2444a1b5c055126215942a986790dba0dac31a86a286d7175c466885b111606743b0434788361b5c29b87cd0fde1d640938055081a13a449b891d068e0dac44784510cf21b74351860f06b2194a228c41b09d211444b9436b80aa24dc1b5841a868f247402a8937083613a436b8565004a0f4c1ec85190a2e4a0c17582fd27120d641a3813b0ca609bc30788ad06da12a21b5c4e9033a1d841b5890a824f01543de812710ba10343d941278f7a11d4093891d081a246223ac96d081a256a093c41b06b618fc02a83d307aa0f6436b8537248e4acc9a18d2b0f9a049c3ac87ef0c464dac32984c90e9e15b424884990dda4cc487b446787ae0f64897842d22690eb621a910a85cb0f4c1ec83ac81c30b9428380e11131115e93887a3111e14242a9902308360f4c1eb9175123a0d648a28f1e88170f4c1eb83d9225a443421a8f58875712f40a1436b86c22902152d0d5091a43b20f3c4fb09de25b20a5c6030e86200a03cc501085a4f8c99b4055883601e40f3850700aa052c41b86d1029626d4233892080ab106c02a807903ce0eac28882a50a0e1854368866f0c7e0daa152c5070c2a1b444da88010fde4fbc1ac8687123a12cc152891a8757141c368881708ea21fa1b5c4e9032e0eac1b59208875710343de8918854b141c33782a506d71eec3fd868c83cf01e40f3836b083614444a589170c7e03cc4a484b309e21b44405835b27de1fb43f389b486d7015444341e7883601e40a5894e83cb0d6c9fe414b8cde087c39640f38e82079415240e189ca1de43bb407980aa01e444c80e112f214444a9877700f2015444c80e112f214444b9841b12521ef44b08953103a48ec3df87b503cd038603c80551132038420d881d07aa0f5c29286d706d625cc273879d12d603cc3e487d70bba052c22989608297139c3ce896b01e6052c3e4436b88361b5c292807900aa2264070881d0ef20dac272896112a6117429b87c90fae177c480436b80f2015444c83d707b21ce435f87c083cf1d040dc414b8f7648ec4a940f38a76086425b886c81c30f5c1ec866b0ce21ce44b94055835615942a980790c5e106c01283d300260f64172814b0a3e038433783af01e6))) (q (q (ReplayFast.packedGroup 6 0x257c0dac59519e106560ca892710d625ec10b86d90e2e05be0b78770832b0cac36a8195043646243b8876f068e1f9c0da868e868f08f411d866b0cde0e5442a891502de24f21a2c1df110906d61958195036a086e10d8217102a031442241b5836a185449141b5a3121dc4388823d0c1e0cfc09286152616219a0cac6d504760cac055823d042230e43b9876f0e361f9c0ca850d037a1a3c307833f024a06d40c88193072624aa0dec23d047619ac33783951255065611e81bd032a049495c433b8c2e0cce82882cd21010b960cb823d047208ec83682cd20810a7e0cb829f23510a9e19581970547031416f8840853f0a7c0cb82db0d360cac062886e853f0a8c15382e5053e065c36a821105b60cac45288af01564ada172c19723520a9c151819705ca0b6c45242e5832e1b5410882db0d360cac96880ab0f490a9e15381968547065c15182a785b622ca151c23d04760e4c0ce819705460b6c1dd886e85470a7c151823d04760e4c0ce801b115621bc36a821103b50a8e16d8196853f46a40cb40c98192079a114c345117d083e41883a1103107a61d188c283cb079443983a1118507961cf83b71101069648983a3120503ce32080f2832f06940f288b7032e079e11d81af1dea0aec7f041af856e0b0c78741a583ca22dc1cf83b911c606bc47f419783ca08f400f856303ce21dc473842914d6069455c8a0711c623d447584270db6087c22e815b11e2065c33884d083cf07940d5870283cb08ec0f288770422175c47f86d507760b2c0ed80ab11e2239c00d92bd11c5076e11d82cb0156076a0f2c1e509ca079c48888f483cf079447385010bae23fa0f2c1df11c606e4412821b03ca23d436d88e708c60f8c3e587e70bae180c47f41e58436244428a88ff0daa0e8c33784bd0976213c47d83690c2a0a7a0efc23d047620220dcc0c5065506de18a8ff2803706a400d41af847a08ec81140758006089c0d7807500fe48bc94041af800603f47bc80df245d065634b86a50d29061e00181b682df18fc0a887110eb21fbc0b584790ca6049495d41538aee1d6a070d1951c124b3a06dc65b0cbe1b3204fc09f24550356907931e81a316242b882690b4101e61da8afc804b13cc28584ff1931008679590e7035e3e7200dc23d04761a0c1cd401399e20caa001c01302de000c25d80210aca009400d855b04be2b243b1807906de0bf44d487bd0d7e175c43285170f4e4e2c22d818722e24bec1d183b5120901e600185bb0529004e0ca80d1000601e42da801301aa000c37085ef0bba008416d82e101c2238447c88ef1172054495685250db619042eb870d10a62402068c0030982065445180db2362034206dc02100060f548f088a7114214ac06d807901aa12ec45488491162054c32092ad04321c3438887b10dde1f343a08191271e22b415188b4832b019c06841278c821d02010c127004205be04680d08043000c26080210bf1049e01080d501c3212416d885081ab130400140d180060f4c1ea878480f312d400140558dd21062010c357004220bc16f88e080430d5c1a683651146000c00d855b04be16dc9fc40138976000e20d802106d2004c03c888700aa000c94182eb0042034420d80b300f2245a059c2190dae18fc0a8833a80ab01e402a892c802701e402a892d004a00840b080130356050c068821908361b5c059807907a60f5c1ec817d0a3204ac27f8fc51f5612341c1891681a302cc0b740218036004c03c8025004211ac25b89490166253c09384e701a21f348ec40d180f2106c31e81270f6a1d0448b40b3895e000c03c920f016603444a284bd00f2221c012801b0042004c235814302561c82068c003024e01e49078887032a02cc4a4858b104e106c012801b0042004c1ea83d7173e115441980d5041e12f423581530f7102ce03c80d0800701e44a981270836185436880e10a56000c2b285530c5e01e43368a2f016606e43fd844b098d06e61ea911a82df01e44a7412780f201541eb83d9125a05f44a540e180f20f541eb83d901c205bc4a240e180f2106c09380030aca154c317807907b244d4068c0e1228d000e00181e500f2106c093800301a215942a9862f03d2077c1ec81b92279077e02a83d707b213e43cd881e8373034400181df0aca154c31781b9088e07a402a841b07ae0f643de893102fa079a0f4c5650aa618bc01283d300260f640f48229090e0eac5a64229804a004c1ec913d092a0eac7e341e9804a004c1ec8493091a12641d58fc483730f541ec81b90926123488e41b987aa0f64153400381a2077c2b285530c5e0f541eb83d9000606e40f482250a8a1adc2298229088e0a9e88f8487224508a603c894483d301e44a780790006254c0dc877903be15942a9862f08360f541ec84fd224644f422387bd03cf079c23789568007038400141e792c2256c48c8955037612dc42e400383be000c2b285530c5e01e420d83d507ae0f644a9851712961b4430a866d03ce11bc4a4816f0966245c4a2880b0c7e0d6c224928883cf01e41ea83d9223e111c3de894481a301e402a83d707b2034403c841b024e15942a9862f00f20f4c1ea83d707b243e488881e708de25140b7894883cf01e44a541e580f201541eb83d90e7624b20efc5650aa618bc03c841b07a60f5c0ef81272205077e03c805507ae0f6406885650aa6) (ReplayFast.packedGroup 6 0xbfc1eb8afb077a02bc1cc8dc91a050f5e27281f503fa0f549388dc903a90e6e297853119fe13940fa81fd03a614bc2998cf30a5a0e4c0e88bbb15f60ef469e839b1c250f2e1e583d4847f0f5c69440af840e14b40fa80ab015e03fc50b41d187aa074427286c10d721a8c1e891ac83a313940fe83ab0ec207442dc8bb683a314bc1c983d9047e07441e985310a5e347c69c89e9096107461d584e503a108fe2738bb9047e2d6a1ffc125017107460fa81fd252a366c0e843df96c213ac5ad43d989ce30ba1ebc1851add0f561c9852d0a5e0efc63984f118f10f4e6c484871af10f463308bb68797139469743c989ca2a721dfc4fd09ce31d21d6c3ad15fa13ac57c43ad89da141463a43ab872614bc1c483a789fe139c57c439b872614b42978c7315f613140d88e1a872733dc1c9842f086638cc67b8393086e10bc94a8d0e87270e4c72d843d252a34321c9ce310872396a1c6c75109950e2e2f985f51c7234e46f043898a5a14bc6ca8afb09de2c2a1c2c6450c8607921b1c3630ca90e0e10b870e86d700f4947434984ba4f4c12d43478c5a18940c94345935216dc9ef81948677085c36c93608667018c74d42b181521734158432b844246dc0e741b7836e406a172c0e5004d0b4e1af9170817708840fb81cf017603040ab42d1818e02fc0ae409d813a385a153c27b0ae200bc151c05101e2468499842a18bbe2f2a14fc6c30d6e19a2004c23100110a062d285470b4508ee2c889fe84531e2459f421d88de1cf210dc361077d000e0018648842b000c4d1421380060a8208bc003022d05ce00181728293000c0a441a78006069a107c00324ed07ae0018a0c83d3000c50741e7800627320f2c00314dd077e00187f683b7000c38441bd80060e120dcc0031f0d01fe001807e8337000c0cd41b580064b1a0d2c0032491068e0018680832f000c91741958006470a069c00301a5055e001815682bb000c0ae40278006009a0c9c0030ad1064635f85ee82971b540a54129842604a2086c219021905be01d880482cf3534269415b8aee0ffa0acc21f07a105360d1847a828304541ef4131875e0e2a094c6d31765043627d834881930a043a5401f86ae4b7200dd3671365004e36c93888023065c16b80110036065c0098a0702620562009c01b0bae006c0088563003e109c0ad8013032e08e411d88c71196233c2069079059a4132009c011047a08ec00d902300260324907810d073e281c49c892f08ba24aa086c10d118e004400d80c9241e0434469801308ba281c46540c9802208f411d801b2046483c0648129073e087c49c41298192004400d920f002608f411d9023032e007c2b18a07084e056c1cf8939125e24ac3cc8934819304340098011047a08ec00d9023032e007c2b188c31572281c46988cb084e231c0ad87cf0191043600981b90021004e0948012819304c446740138026006c1cf85d71041004e11e823b0036408c0948830802304c4094823d0476006c811801f0022004c410820f0191004e009823d0476006c81181970ace008c2aa801f0ac60044381810d1186231c0f28bad1196109c96891ed09ca143c46784830d4210343cb90cf029a437a086c01b0e0608f411d902303ca079a009c1310026050415c82b7021905060cb801305a208f411d801b204608e4461887311a603e42928129104246a40f286db05ca0e240a0808905260db41b988bf1176085446b41418ace15542b1855d109605044d491ea82830e9c463412985be065a009c013032e04c48d440138252006c00985d711a5004e00d85d7025205040098525047a08ec00d9023032e08e443981e5043e1b6c0c9903f20da0b4c11481eb0ee60f241a6821c8027065c009815985be20820a0c129047a08ec00d9023118604c62eb801b80360ad4214412985ae065a00dc23d0476006c46d812903d20eec1c9819d10e504a6094801b11b60a7c2b385550ac61574098814106da4b020a0c8bf0282235c1a686d5042e05bc8c44131853e006c46d81290282159c2aa88bb0c6205640984141869a08e41b78373117e22ec4258151076a056424f821705ca043409887710622198c3888167052d04a614f8ce10b6e006c11e8129082a22ea00dc29f003616e467041298ace08f42aa8303280d04360cb8239047606d200dc56700461554008810d0036244c153889707660564098863106e605044358129032904c60cb823904760cca00dc10d0036077c09883b5034904c6195801b018a04340cb82e50262064417682df105906461a3832a82b30b940cb8239047606f2098c19705be20a200dc6d5021a0d3419580ab0262064410881db02b2242400d8903257a241a0acc2e50476065c11c8159037b0c4c0dacfe1059a3f4a0accc390ede1f9c36a8159037a1a3a0cac197047208ec7bd82cd1ee10646086813105ca1b541a6832b10f606441b9887d04360bb48c488810ede006c3f3888d243613d41a2419190f6065c2b38555047208ec318833b112504c61da83bb10f504361a6823b0656065c11e836d06de065415186d50776086c1b58941108a224c43e801b072a0e4c0a8863f021a223433581910a4e04c40da888886d70cac15183a3068f065c0ef80c505be20c2151c197124e21ac4bd821702a21b6431f82a3032e08f411d894100360e541c9810d12e219ac0c885270262)) (q (ReplayFast.packedGroup 6 0x405494a8a4720222e14806821902c60d4a097c26b017204b40d7812f03be010e00885b520ca101c4fa82d706d20d845238b27243a471c09a8043036904be15b826b20fe004415a80bb0dc216142f785e30bc207ac2ed40bb83be09ac05c812d056a0cb483280bb0bde194409786dd0dca2e149e38505043e0d4a142c1fd04bd0a0e00a85b7052a397c4d4426b878a04b2101c0110b5215e42f682030325077e15a9396825b04b416082b9058a3f7c6e48ef28337045401340bb8446004418287c304d604ec05d91a703364b940ef80ab01ea001c0b2426b860a46443e1412f85ae2a8a05cc12d04ee09ac14182851fa63abc05c9018825b3ff415b82c320de372478b412b8256261c097897e825704ac096899e86034ce41808b8681ff07cc10280fe83b3045c26d41198232057a05bc2c301de00d40ec8035016d0dae1948f9c85fb081c17e4333822e1382188c311063a0c1c7c243119f220c4484643159686243c59b430f83e248f2185cce70a7d06de2c081b71ec10186030805d02c9051e00e814682c710cc0b141a983520c2c7e384931f510c2e24384891f5d06a63588fca82fb06a41cc839702264c040be4305a29a2cdc180c359059d00ce019833285df00cc1b5423b806608ea06dc03301b50bb6019869885c700cc354418b8066062a147c033060109f601989be848f00cc303423f806628da104c03314b5081e0198604823700cc08d42038066497a0fec0330b2d07d6019915a83bb00cc36641658066082207dca3d075902e602c828f242502be9538c671432118463b403380661b2435c9298806702bc07d80b903fa09dc05781dd199a059405c803300da10d411f842519a507760ee80af03fa0d3494a91ad196610041ff91b483bb0f4405781fd069a1ae43628ce50cd2100466681dd1a3e126465c41dd815e08fa07dc315196502be07d81fd069a02bc2008d9b1ba902be07d81fd017209f4017834d006602bc17787310df207740fa8161262e0c120fac6b90d8a07d20eec1fd017209f407d834d0d721b14246849903ba05840fad1ad0b6a19a20eec03305de1cc437c8577005e0c3c98b8daf1a3e35746a340af8a5e14b405781dd0a2e1a1407d81fd017209f401780330a62392c1c58575048e1cc439786f90fc618843278651098612140b083fb262e38b20b2c1fd069a02bc0ee82030a5a14c42978bb70d42198428d86332332130a07dc0af1aea077205cccbf03fa0d34103820303ea14cc05c812502ca063c1c483f5252a35446be8cef01f636046b38d8281730b8c694830b0172121433084011b3212346bc42e383fa0d3405781dd040614b429782e3090a0bb418591ad080235e42468d990d4230848cc851a85db07f41a68de285c707f41a682030a5a14c40fa82ed0173167409280b9072633ba0fec2e303fa02bc0ee839b1b8234421cdc667176d0c5694a8ccd072632e424c848f19ca345466b42e383fa0b8c18a8bb6871335e42478d891a2a37aa18ad2951c66199c6e08d4f091e39b468a84991ce10b8e5db82e31b0a334c6c0803307f6393c02880f111820b0470942e38d921ae42f7929507f60b8c6668d791c5a014401980f11b222302171c3fb006610b418a8cbf199e15dc01d844707ba01b43c0877b0e661e842a482e308d10c563f480f1085a0fec2998315142635f218ac42d006609e403643138e561bb4998430b9b12347c6944305806626ac7258577061d07f61828cc51ade2edc1858df5024a07f424c8e06861700cc20083f5252a12146fc8dfd19fa03b406443059ade3314017852d0a620c142618161061637d45db83fb1bf20c4c13c9316862700cc37a872b04f20bba187c02f08e50c2e2009295017233f2182cd371a3e38045db86610802381c2468df485db063c261423f99ca335c2468ccc80672edc019830b05da198c2bd823f22ea35aa11fc0330af60c2c33182ed06060e248ba83231b7a34c2019c23f1b3238a419182ed1bde358c08a830b060602bc0ee8185006646b46918667017108fe185852d0a6208fc6b983291a7a0c143339290860b35cc1948d3d06160c0c05781dd0172340c0e68bde847f02bc0ee8325064e34a411f80b919de07341cd423f864a0c9c18583050a5a14c411f866709850c2e182830b1c0e37c41928d6e86170c141768dd70f1a0c4a176c30305da0c2c182830f1b320e946b742ed860a0c0c17683151be238a41d2c0af26060772176c2eb05d90e6e1828303047e0512176c39b05da35ca1cdcd3d060a36f46f84393815e28740ee434f869e292a1c4c6350c02376a182c305069a0c4a182c3050712366418d8d7287130c7c18b8e28860b0d343c68dab1ad60c146b9431386260e2469b83171a790e2618e83231be10c4e6b78d29063235ca176c2ed1c520c2c6f742ff8cce4c32176c313064a376a10dc0390ff107f610181f50cc246b4203818e83c3087c31e821a83a713f42738bce83a313f451840af875613940fa81fd03a61b0435c83d50d4602bc0ea82c9233a0bfc3ef853124e60bb429781d1072636f41ec8dab07a507461c4852d0726300405784e503fa078416f8a16815f07442968393015e30c4176c4e503fa0f541d58761079102be1c981d1015e0e6c29682ed188d0e6e36081fd072d0bb62968bbb18aa0e941768dda815f0f2c296839303a22eec36081fd0736) (ReplayFast.packedGroup 6 0xa0c7ca413d827a06f216cc42d1e990b5e4dc83511301007600a801c858b4a5416040818dba02042f741918d660642161c06104ad0b0620484b517410aee8029001088e400a15cc49503510ade0d4849916990abe2e1867d03250a9e226864b0325074627381d0821313ec08442a381f645c2143c1170ecd0a0e1418495092e42d2141d0b10932432a135c1170292138200ec01d02bd094e0f982050201028605080e6845308840e742038bb619cc0c941df83d219a20bac17502fe05920d7c1370369058e84f90a3085a42920a9cf2b01de03ac7654043889e010c868414f84960134104412f839607140b240cd85e2009a05cca190c2a286a035c57d029d017685483291f15010e227804280ab0bdc0c9404f86d643aa021d0e708664372017c01102c5000605c805501fa00042da85b9005e010c6e484cd00ba04bc2ca806b019a0ae47558fcf1fce09b42238fe507ee013c21682d71659033605c80010b72010c2da805501fa0174097859500d63724266802f1d5e3f847e9826d059a2cb4808842d201a0fdc066412fa6524d9c1bd405d8172015407e8dc9099a00042dc9213231a017409740b980020ad4037c5b9272d0156203800180de4a540a98001008b4cd414b400180de3724017805505723fb40a98eab0002004415a81af06923f3c02280b8835f15342ab8559000617da02ac06f1b9213340a98001005e077c0d7829720323abc1438dc91fc2166402a41df805e40640a98eaf00de37242668001035e0a1c6e48fe101d21fd402a918d1fa506be94a900c82a701bc6e48001011a03d41fe84cd025f3724017880f265201ac06682b91fca111c7f340cda022111c80740a58ade4a8a037c00101fa02341fe802f056a4784035806f05720b147788efd1df20ac42238efa80df00bc15a90131dea403c15d84471fc20ac4808406b85c20ec2027d00d05723f8a022c04f0b120a1c018856f00d5000615a939704c2011416282b9005e010c000829700de372405280b9a52a3f8a052c2b5035e4e5a037cf011de23bf474a929b0b8e005400e80a5055e397c2f786b3072e3fc431c8e0f0b3200b47818ef90ada0a8a000c2b5272e011415c802f0086021c145806f1b924d247f68fe91f9e3f9c00084031fc5000615a939704c210b400082d9025d01be15a939700860a2c1308045058a0ae40178f011de23bf477782b11df601bc77b83f91df2014c572878b0de20b5c129406f9df6162477e856f0b3e1f740028ae507fa3be2022c2b5272e00bc0378dc91fc24064021901302a63abc14b80f103be40340229349019a02642cc80b883bf00bc80982b5008640640378dc91fc24e5c0a981af852e0f6c99a41a387d6130a0a9c261007a0a2c9a48fd320220b340a9900d07f2403c1148ae482a710b4000406f856a00bc77a82bb1fc24a6c050806e825f0b5c4f0406f856a4e5c01782bb1fc20ac480c8043202603bc05c806f0b320a5a037c26105160fe47e9900d0b1201ba05cc02f202640448078455088e0b5c4f1406f8ade2a0401b406b8e6a167c16c91a0805f068c2dc8043034601ac20382b5272e16d48328dc90b4e16d407482b705820ad42668ebd005e09e41a4903f009e01bc3798005017241d41fb91e120ee4ca45729078817309e4017804f00de1bec3c0815323660c0c30d84392102308483e406b85820ad40d7929b0b8e0294157806b01fa02e49cb406b85820b0c15a81af00d63c1c1318291025e4e5a0d1c1a303be080c14b82b705823724266907f1d7a0a9c2cc907684070adc16082b5272e03a46e484cd20fe3af413d8571005e0a9c83b918d207e013c2c48cb48347077c15b82c100860ad401e820304c202341458dc92692133483f903f20f215c42c4859f0fba1f84002877f15ca41dc1fc81a320e9080e15b82c1056a4e5c1fe91e11b924ca4266907f20ee41e413d828283bf0b0c1608043056a3cac79881df01fa3a649cb82a7052e166479341df85820b0c15a81af05623ca42b8827b025e4e5c1458f070b12167c3ee87e1000a1dfc5728f2707f23c940d1c42d236502e62f5820280d7163c008929b0b8e15e400a8ff10325010e05c8043034601aa05cc2b500860ac413581df202201ac05c808d07fa165480790130507111c1d841df84d602e4021806b025e068e6e480fc825f0b0c15a82b1011a0ff42ca83b11b923ca479384471e5504b6190901a80d7077c2dc82b5008601ac0ef85c7253609ac80c812d0506290c328901b0afa17da035c1df14ae077c2dc81df00fa010c15a829500d636e46e1406b83be023c4ef82b500860b0c158826b017204b4794835f08063cac05d8f2480ab403c8f081a326524042021c2b500860d4c046829b0b760cb4097826b1d5e03a47f082bb1dea02e480983fb201e01ac02893292022111c02a840120190156018806f0de610b402a4353808616e4097826b1fc20aec77a804301720ad480c829b007a4d24808840307fa40348079013034710b42b79331088e01543ee412f808616e4021829b011a023c4ef826b017204b426682b7056a06bc01e934920f20d7c05d840320e902ee216806c808704bc1358fe103be02ec15d8ef50172010c096416383460e6205dc26b20320aec77a80b900220ad405d864f0dc212ec14085850bde069c9e387dd0bca178c14f85ff0dd2130499481eb0c1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1fc06980890535034e00981f5003e000406986e501c32c8400f8001164a0cb4591807f1136004c113808b096e487417889f5163a037418781e106a2069413340d38bde1784009801b0bb501862f780611cbd004e00f800101c2034c00985b91341004e06985b9003e000458a8001003e29140708b2300fe085c069859d02a2004c8bc87f30fd61c4c3ab816b08f20494175830d066e2c4a069c0d301f3000436e824c81c316d403f80d30dba17bc2f1801103d5034e0da800101a601fc383822b01f2167400f80e90b7212bc2038a45164a2c445918b15163a094c4fa80fd08220d8c3f2833b049e038413e80d917264a6c7ef40d9859a03620dac0f90b3a034c00f80010b7229145928b2316322c8428083691a3a18fc58a40f980fe4fd4069801f000229145928b23042e0da407c8a0b16424d1458a40d38b6a034c11c807f1b960f5a069c07f003e00042da80d300fe007c00084bb27f229145928b130cea2c82069c6e10bde0a7c670889a81030a9c0ee407f81a6092c0268081044e018403f828b051a19640c882850d5e082203fc0d3010201fc069808104ee07d437f40618496013402c865900c1020606981fd000206d436e8081051a0932040c0d303fa06d411d8d5f010107f611586e5095e0bc40fe828b051a48cc07e92951b4907f6125804d04ba484c0c881fc8477034c1be86e10b6a17bc2f18991069203f20dac1b501a60a3414580fd03cf16648f141b5869a007c00086770446034c37f825c82031b841b784aa81a706d406981f50b7204040f3837683eb022c129822705e24f140fa86dd03224a5411d41f58b2a2eac90f8a0723ed079e0da80d3069a007c000837106da02045918173803e000458c859d0b9e15e444d808b097a4d9c0f3825316422c6c0fa821f08ba05cc1c38b1c836b09c42dc81b484e3034c0da8089052d06d60da810106ed06d608080d3003e00041b68b15164a007c0008b2301a60d3425e82f51641040626080d381a616e46af40d381a6040414b808106e90406069801f000203f432c819101563724080820b0456088c1cc8297036904a61d78128836b2c945908aa1162e1b5495b410181a60a5c08080df243e03f41bd86e10829034e04680d282df3fdc818902b1fd2043c809410d8502496c0b740d386f6000400f8a45162a0544033834d003e000437080d30bde179458d40d38002007c25d8b21255a1c443e6810d1631007e00f81b501a609c40008367043b08cc756826d1fa101fe2c78276803f08e410e801f04c2484c0058015002e01fa069c27104c2034c1bb42bb8022064c01381350651034e10e85a7003e089c0da80fd02ce27d413e85ed0bd615e4138899d096e0aec0fa82e3062a004406942bb82ce0ca41a9421d843a09848c681b5003e478c9e24277844e0972138c261018216d410e423384c609e413b8eb6843b16cc0dac08b003d04fe37085ef024f000407c401f800208cc130832d06f6007c09f82db0b3a049c20391e101fa4ca45c18b7514aa2dec36c87e504c60aea09fc6dd04c212ac2f3401f800208cc00f832d04c2000413882db170a2acc4f28a54824f09848c683fb0bcd030637084aa803f007c13086e509564964000832d08220dec11984af0bce049c1fd91e1081a0b6c5c28b7f16fa185410e401f84c20cb41bd801f073609842f385af0022088c26183fb080e03f408080c1036a016c317813f0b5a0ed45c2439b84460bc412b413f802204fc1a0432d8dc200042da824d81f217ba00fc001003e08ce1b2835514b1007e000839b065a0b6c00f86e5170629545ba85ef042e08ca00fc39b0002007c1269170873712ec370822300020e6c5328ba317a6054436a923900ce487c2da82f101fa105616285ee873700049df9170849b09841cd85011709007e0008a6517a22e8c00f824d1701049e5c18bc9174a2f3412691e7024d104e1d08adc88231b6436a8bd4881b298452a8a6714be29a453185290c7a1b642ef866d0fb109c65338ac520ae2f52133cb9727162ad2132c04d04ce09c41328cba86cf0d9c1aa8ba484cf013466182671ad9102e1b3836514cd0e6e5bc8bbd17360e6c52e4347a5c60ff42cd429f8bc2178c1a3829e84b3092c12c83ff809a07f21fcd10723263cf20d7c2f306e904fe09f81ae87ef00440ea81d7007e083a1dbc501076d03268508ebf1ffa032485343dd804e331c0a643d9829208ba1d6c465075a3bda1ebc6e10b7a000c2be866886af29441ab8b4a87a70f4c41e87aa87ab10f421784391e6d0f4e3d58f690eaa26ba1e8c3a718e613cc57d43a789f60e9a1e5c3cb07922d721e5c4ff09f62aa211dc40904762aea1e4cb6b09ee2ab21dec01507e50ee611f862e876f143455643b196762ce459e8b43164e150c5a0438986ba0e221d6c4651359048609090c108763c7a0edcb6116be29345ac86d125e1046e0ed8027023606e2182d14d06090eae01982c0874b2abc1ac8aa4873f139c586439b849a007a1c9c54d0ab218ba053c0a7029210aa19ec3b706790e2e008802686c329241b08a52860b0c141c4c367059d0dae5a7835916e10d4e2c6864c86a3089c09e91c4867b0e7c1dc8af2865308fc103833e8643054498792ae862b15e42ed4201862a2d1a0c7c1f30402063a178c077245101fe03f81b51ef10b86103833c850715ec11f8630837b) (ReplayFast.packedGroup 6 0x7e025822b05e24b4400985a70b5e280c20380fd018a147c009804b01fa030c4fa8253045600440f28117003d01d603a83b507762b8a0afced504f240ca0a6c011034a08a207ac441037e0f8a00ec0f5003a034a08ec053224e3d4c21a910680a70f54029410589160ae488840f582221b8a070cffd214e197478b40898c323ffa03acb0f0766310a025c04b0b7201d203bc12102ee10f478c40758096006c9fa404b8112012a02ac01100aa0e62025c0e1002601dc06180bd0156012c00d8011020a1f0c182822700ea055c00b813506a20cdc07a8405055a04740b24105829a012c009807705920384062801b02be4ca42008173020a339c29080fb217642c421690c082bf0fec8f0414d80ee004c00880e1018602f400d814d0f860c1403a8157026a471a0a6c01b0096467c203821c827b2bb41f0410582c605340aa407780ee03f2070c5b5009501de203804b8096038403b80130592041207dc0fb079104160c8813c80ef004c164819100220e541cc811d00ee065a070c0e101f903a6370866881c3012c00982cb055200440c8905d072e16f400985d500ee020c01382f7019307940ca83468097006c009800101d203840af80c502d6012c18285131ffa429c75f85710a7a42848c681052085012e181816b0026057c06180bd018a038400d800101d20b240088e9102aa03243e1899702ae0d44290807f0096405c4608ecc81933ff4853906f01923afc37585990e520e34821416b8026057c06280e10036000407482c925c6179c0aa935720de410c06c83fd2141057e07e80e102be0c14009801b02d6038420183fd036905ae0af80e10026174400d8403232e189c971841f0bce2cec5b08b4916a2078c5af414d82d605320afc17101f905560af815482e305c400980e10036100c1fe9357036b47840da92e30bcd06d60b9841f030f044c1654177824242c20b9c2890dc505c60098011030d0386370801b002617442ea80e1018a02f400881df02e2183c00886e1095617bc0d385e70bc6179456085ff0a26148494a804303b22d745b08b5107a2087c9cd41718036047e3708011053e17ba070c0130baa1b8400d93c5095616f40c885ef01fa417420186690bca01dc04180230c6e19ec2f3860101c2148426f8cf3076205c41ab811e82e305c44e5817281c3004c2ea863720ba03fc46e80e082e705c41ef82d3149905c627d841f075a014c183909a8047004414f401b8026175c00d802303fa16e404682968047006c011866702e105ae16d83bb07422fea0a6c2db159a0e8c56d402380364b440098023017a031450581910bca2b042ea8011032a05ac03a814d0a3d05ae4d2801a82bf0eec1d08b5482ab269c558415193d618ac216864682032d2c5b78b4316da078c5a9401b820216e400d413d8cb20e62080c01b00460234080401b8026008c00880ab0036199c20085eb0bda0bfc1bb808b0b4e079200dc01300460b2406280ab0036064409e8227031a19641298399058616cc5b78b5d155a2d4c1db86d5042230ca09ec1910026008c16480110baa02f4062801b069a0dec37080030bde1794560813d07c2148494a804301a7034c544413d835e0e52011d221004603f40c689a480474f149108022823f2dbc52890571559034e63c905715f5008e00d834d0022008c069411b84a24cfa069c11b023e415c069411f94a20b6c53b411b95ae0b6c55640d398320b6c5b7408b800e0ca202ac2ab00aa0e5a00dc08b01a6006c2dc810183ce0a5a07bc6cb02350386008822303aa007c28b40df9b6e12fc8dc40d381fa022e046801b803602262eb8012803b0b6c5678c03109a301200dc08901a600741138013278a022c00d85a704a60bc405e80c306ee17442f685eb05750226008808881bb2d3415b91d5035101fe27d807e811300741138089243e034c29a801301d24f1400d82f1032201d40629295265205dc28e80fb1576061412b8377096e1564393830308fa18bc1e940d389820072044c18d003b00741bd407f89fa13fc57e40618a02140c97a405387f2464c16c40238026061c1ba401d86ea0c0c3708535069a004c07485b5020206442f785d10bca199425a801d01fa19641629177018a030c94a80170b6614840a183d309c2265200ec5b50dc217bc25a85e50026175400080e900ce01dc1fe8083080600740f6822301ee008c0088002804714d429086db0046014c0309171097e2bb2030c7af24d6047a029c6db08ba49343e4879500a61ebc28085030f062baa029d13722323d4c83191070b0e014c21a826f24c20d0a011c02309f62bd463440238db6087c011401d8dc217bc2f286cb002617540c886db0a6a007403f8011030e069c03080890a42007c51e9063220e172489b913909324b0c137926f149d01fe2f780130baa007403f845d002202262f785e50d96004c2ea8191030e069c00f82a315da12fc0d0819720b901fe00880618bde004c2ea801d0bca1b2c0c886db043e061c0d3801f01f6008e8f887cd00462d8c16d8c0680471c440aa92111505007e3e983dc803b1b2c0ff815f003a008c08d401380fe007c0098089113a034c11380011ef2037406f830f027a0c0437085b700c20a6200fc001003e034c0098b1506b21c52069c0d30b72038400f832d00022c8c069817300250386009801f000212f407040d38026)) (q (ReplayFast.packedGroup 6 0x2d5c4e140ed818e02fc0ab91a6817b3e74868848f21c901d607d84bb017a0a643e180bd00ea03ec37280ed083e17bc2f185e5158212bc1de840881db02f407d86e5002617bc36585e30bca12bc20483f318ae08940ea891081ab4314791843b216901d603a80bd8b7216d43e185b501f617ac37280130022169c06a80e701b24e5c2eb81e5048e08dc06f81c10fa2270c4c089c51372085c05e40e7846e099450289bc81b317ac11f80e7032503562d380fb0bd61b940098011043a0fec25780d503460ad40f282c901b2081c123833901da12a20d1c013019e040c8ae891108fe073425440d58bd61b9406a82b50bae0b240c980d9809a330c6df933b01b237da06ac013019e483c6e580d481e7307c6128c2d185e03cc61a40ed8bb203b40a281c70a89047e00093b281f7068c0f68299023e04840d181ed0422047c9a785d10026004437085d503be0a642f783d70bca180407d867e842308140f6c5b50347068c0f682990f8507b62dc87c30345005e2dc8016834707b40d18031853200040184205853200f20d1cdc903da068c83891cf0409068e0f68299269e102400981a301ed07060e0821108761d7a108ce9704da3c12104c9c11332271409489ba83db16e410e85a70bda17ac009801103fa07941fd81ed040e08fc19c868a83fb16e401e405780ae4124166907281db07349154075853201d2044c9c10d3a271203ac01301bd00c6139803100ea02242b8820909720912018c01303fa00c44de40a593b20da44c14031842200c40768ec10c223ada018ce971e3200c40528f0484233b1c0768f2084131cc4395877f0dda167c2c49045208e00dc78240a381460592052c5891e42029478c4057a162432476280572091081686190ad208e3b0c02bc56f00ad07f63ae90c3215a411c3088f1c83eb2eec5da8461139d07b6009820504ca37ec40780f6807300e41dc41eb85be0d6459441e7845a032e13e80ca832708fc1f2402f802212fc01782ab0325078e19c932f0681078616f8b3281c3038406f41c19d8209b482241218242070497641dd8b7e270a072c45901ca484a0edc21d04664d2a0ecc013019d07560e2803283830d7c1a7412186ba0d941aa8a7c80bb01747fe407780ee048485641bf804a13f41cf41a9984e0e8c62141a5864a2e42027c04f2025047662a83a318f1014e029811d035206920dcc269048506de9d089e0836b44cc8449127021e426a03cc07915c20eec61a41af8e4a06da03cc3b300f106b686790d108623c920d4c43f058d05760fb8416820b05741fe84ac81bb03740d484970209034639586ed01a1069679c843721f505b60b6821923d1068621a911682e344240b89128833b0e241b083690bd1065e7b390370932407a0cac45508a607c40ff82b2806b00ec01a4177a1ce3d4c0d68fbe82e310d47aa416b80463c3421a905e80730f0c0aa4035806a00e4771415194da108c6db40b7886202da059c35b016502f636880bc82230004460410d80020ba2085c08700fa0e2a073c5d30b9e00440c940c384960ffa05ec35b117902460ce84dc80b30f3c085405784ea1cd2001c003007b004c9cb4023a0aa414c2188f08802f000405e40038026030c00885d10baa000c01e82c90196024400b83ed00b2109c02b864f0dc216d42f781910d964a8494a84bb096a008c33280e7241611fc0dc80df00860544080917f07623da419181a882030c0c1978f731ed226bc0d480fd8b12086a073c1cb01cd008e0c886e10bde17542e88013002207a42eb80e90046179c33d8d690e720ec407dd09101ef237c38240578026030c001803d0196101c02b8a0b1222089436580e7838a0bba02bc013080e000c01e809100b2030c06585bd06f6179c164819125420fb400b85d700ae040417c88df212219fa064c5d5002207940ca859a80af004c2018407007a024406180cb01ce03242ff8057098503262ea80110191039e05583410672071c0e082ad05dd000e009800301bd038616d93ac803b415483384991ee9000e00980e100221b842da85ef0baa000c2e88191018617945608403003a199425d89910c9e175c15a8151075a039c3a6867f01ee06bc99f40f79d06043420e40e78ab24cfc15f817d0a42039a070c37b003903062848507161d00762018013080e16f42ea80c30022007437084bb01d2000c06085ef0c4a18043a685e515820382073c0fb023903862f3801301be107c1d692ed06ae0b5c2318310803b004c00e80df8c521a9a00ec01d0f86107a00ec01d059501d630f90b2803b004c0618cc707da024401f84070bca282c1fe880f03e207e42eb81cf00ea044400e40758026101c0618cc70bca282c1f68091007e0ff440781f103f2175c2ea81cf032236dc1cb85bd00224b8c2f3859b03ca037c3e186010cfe4b5c070807508c645ba070c0e1214e162482140c586460c947cb40c3801a203205ec40b13410236013805583420152041c5cd07b20852025c0e701ed007e87590d109323e7200dd0ad1f22126486240138026175c025822b095e0bc400f8a0b0bca2e8400d91e301f9006e009804b003e175450585e5032208ac17892d10dca020c00d80c5017a147c00883dd034d006e025822b003e282c2f1808d04ba2b9c03385e1097a12bc25d8e510c4e006c3e1841f0bce2d7c0ed8a4d16c22d6436c83c72569) (ReplayFast.packedGroup 6 0x7601f80e90ba2175400885bb0dc212ec91184b506de0dcc32782b5003a02ac1649329000e26a40d381910bc617c4022807d010e0a2c03c826b011a008c0d7930101b9008e01a802300b1023600881a102320e52011c035004603ca02cc05920c6065c07e913680f3145c29080bf035900d601a8c430a0e30c201ac4fb09fa30d2011c023186e117c4f9402388c601a200ec03f01d217442ea80110b761b8425d8385244612d41b782610c9e0ad4165811302de01f4043828b07fa03240c88559003a014c0eb826b00f2045c09c401d89ca145c290873902fa12040d7801d004606dc16f89f0804700d4046802302a60b7c034401d81a200720b7d223279100fe07485d50022366c1c286e106de16ec0d38191007e0112074c0110baa17442da81e901d105ae1f084630301052e204918d005d03460b883ad02d603440dc412ba2323b5481982dd226d02b627d84ef0a0e3262034c9f7029627ba004c0ad00d2002204ec16f025609fc04e41c798ae084a0dcc571037106fe2e59398833708f40cd41b18d960eaa0d6c56707b905f6341817c821f06fc087404f809e154486941a380ba350c18441a1855e4a82066c33f00920332036d10700da40ca0cac15501aa08220bbcee91eb612447ac412d87fa028a095d0d100da404a010c02102ed03c611b812b22de3e2a073c0f101de3a72051c3fb053501de03b80a3057902c605890c4818b107c238900b0d2642d203dd05b0dcd017602e819500f604b47b0407b86360c647b7405d80ba031480583271ebd009e11080e720b62a34042807b004d020635a8080833f1004201829a832b0c7418b831f1f45046662b811903cd063e03c818e83273eec2188eec83032ff450883a11361011e007804705a9056e5d48075067d05262dd8403052e47b406193d4816f405c79790f321c215d405b41118482044439480eb000a092477240218362008208ac115226612447df41159f8644d4245913881770cbc0e3404f9a0a067c0e6403783a2081201ac19302b6409c2b69024803b013c00e4023875a00d412187290e621d443bf8115006e008c0d185891b6100de08a842d017600dc59f8f42822b05ac59f8f45034243d2053c1f908b2029a01fc181007e195c97581150c19027e0e18458811b027c0d64031829200c202ac2cb011a11540ca80550385084e0088cd9042508560298a6d059508360c6800283670b245d8933e805701445cc802b0a8e0fa4379412993e627dc4cf812913dd06c60d881b31dcd02360088db701520232098c9f70262141c4f84131930e267c4fb89ef025608343688130842308445a140599f823e9c7bf8f751f6a16242b782cd00b108464db8b470c2a13f43c84133826632742788c96840b28d42788a2c83db3d4c0758ed483d70e3c16141e18a7a436a0e7c1cf1d65077e002854b081e0f320edc73f029a14820ecd30d067d05960b280fa82c305540b9816083ab2e2c12b4117874e045a0e7d0291b3e40ea0e6d0d31a0a156419941c7830a2a7a0e2c1f903e2073a0e1c0e305c9070622c80e3057906a68768fa1091e43520d2c5210e7e0614114409f834a126404f41a590263cca0b2c1c9038605920a3c00d028d068601b81a0817705ac21d80bb1e15068e88084311e7d063e238818e8327056c2ba85712229063e80d869321ad05ce0b9850b0a122d820b9cab10a0e2aa20b0c2a521e5055e80b827f21a903b60768c2f09ce30c20a9c1a9076a0e7463041398a9e3e8208bc3d109de1424585410f961e13c458540fb80160bea076c4fb09de30fa04fcee1086a3e6a04ed083212a43ec087910481031af436186c7010101de2e2822e80eb0c2c982401d832e007401a827f0ffa4422027c04f034a40dc1938f6680e70b3c1b48a7e80af072c0e282ec8063045c271402f80ea130403a8011005e00c404f829900ee0c14009801100ea00c404f8077005e0a640b080570bae18cc139867f0ad63c8c85a8ec9201615cc039405780ea00c407681390026004404f8077005e0a640e6934f0bae027431980df00ae19fc283869f01f503b604f803100ea0044073c0ed065500c60178299006102c6856848d217d00c601880618bae00f2018c075097a039c017829900c2004c018828903ba0dac4cb83a5076e118c05885211ea5039e0178272813f00bc1024061802649b4030802f04e60a640734061805e027c0ec82c904e60a6402b80750026037c03084bd0dee0222073c01303ba07ac073409f80ea07642eb809e826713f42738c9a81cf07844e1407780ee055a06cd3050d0614fa06ac15301de03c474c409f897a148203bc13b01d900be00981db052600bc0c9830500ee08dc07389bd138626dc2f585ed0bae0a0c4e2861701a901de0c9802f0526076c03a801300ee17ac2f685d701be19fc04f81330c6615ac1848e0505f9027e009922b013e026c04c81630a260f0c0ba407780ea064c017829303b6004c008818f01da336433f85eb0bda175c14182fd035d00be14981db00ea036409d81930bae00bc00984bd0a4205cc03b81dd074a265c058850308c63d4a017c013032601d406c813b0526076c04f922b013617ac2bc8a79002600442eb84bd0b4e148407b8333005e0f2c0aa90e681b301d40c781930bda17ac00885a701b207920c9c2930079036606c82e082af04ec19540fb938a))) (q (q (ReplayFast.packedGroup 6 0x11b428b83f700a6082c015802d077e04cc544811d0706311a016d1a300d900ae01b8a15131a02e450d866d02d1008e2ac8011067e182c0188056803f002c001808707fa100c16584c300b6042c05f85d90a42056c06e400b830606341a04009937227044e289c303ba0bd2002c00f00460cfc1a08015002200142dc85a70bda10042f581e506520bcc045816706f602ac25e80590329001600780230682175400a80050dca12f450581910d960dec14b80451b5a0a12002c00f00460cfc2ea8015000a002425b8481003e148401582f301ba47b41fa800b0b7a0754064402b80824a548f6800b008e06542ac825b0b65007e0078023067e00540028009096e12041a0817b0442016494a80ab000e0644019840880130dec1a04005801e008c19f8341069a005400882611716130c2508009003e0bcc0f2858307de00d48f18521067e0c0c15a82cb005a0e3c1c8802b000a14fc2228113245900d603f80c101a5001600e81cf04821ca439580050dda0f3489091230ada167a015c02d0a424b2408b801d039e05dc6d88edb0056448200fc0090baa003c011833f260a01048f6800d252a4cfa004c015001e2e2c26184a1052e092c0118261067e0bac1a085d10baa0ad400881ab006a11b4253930501b24c0403a837f055206cc2c1825501860a74164820b03e2033436781d7101e0f6c27285930012007c05781b705be285c4c680b313f5007e00f82df14e2300c600937517c9007e50b898d14324dd44fd4009805a0cfc1758341069a0c0c00f8009015e00fc8d193ad0092280201fc45d08c6263c05989fc801300fc06a8eb104624b54394872f0ed20f0416f804b01ae305c6048bed14ee23dc30a852b020e3d1c0048ed6809714e407a87cd0f960f3c3d687930936110c30e861301d6077c769403f807e28044f38a33009328842d88747054100fe29c80f502121f343e487cb0f5a1d143c9849b0886025405a87010dfa1da43a483c1021a18541508a22803f12743d687cd23e200fc0c980af0c2a007c51a403f805a3d9c7518fb100a2044201ac5d50ba20044040803f02ba00d41fa84ac807f17542e8801101020b442cc84ac806b0b2c0eb815d0092145c0cc84ad02260fbc1f880308047004401185a703ca17ac2f685b9001e00fc01a84bd04a248ac038820705fe0ce201ac0110046169c0f285b9001e005401a82f303b20ce201ac0230bd617b42dc8d9b001e012c0c281350069012e00880230b4e07942f583fb0bda16e46cd800f002a130c02d837b006900fe00880230b4e07942f585ed0b72366c0078137057e0bfc01ac339005e368c147402785fe00ba011cd9b004612f42578a0b08121b2c2d580fb00be018c0b289108047366c0078023004e02ac66c922b013602641a58175030a0ab419c4027804614846cd800f0596011401383c3006a06140bf833903d600ba01ac2cb1b3603ec01a832f02a2013a01ac257005d009e0228521023612dc0c283391d2212040b040239b36003c00a813b0986009c1bd87c30045009e6cd8044803f056416f8a7706422fb200ec0e703d9003e007801f097a175400a8027252a366c8f684030802002c00681db06ee0174748801c804f007c00784bd002a00440258407030602140c6819100ba00d401f82c9004e148418281bc807f060c0c6805d006a0b3c0bc8189059602ac00380cb254200fc18282e70401012e007804b002a0dda02bc51701b9010629080dc8067037439f8517025e00cc0208056809700bc025800f803e023c2dc8261097a175425b8073252a366c8f683f505360b2c005800d001e0694038808d0bca01e4911408d80b2069408980a1031602340d7838f05f1023601a808d08fe480c28980d50251023608a8177016e03bc8b740798596114c99f8b4514d901ce00f808f00d316e40224059830a06940eb403f80d227ca00fc01f002a0de200fc015003e0674001803f005e012e8cf814a807f4a546cd8401046e017474889b680473a4420484a707d603dc058401f8b7209842ea8015056a0a6c0cf8087032200fc1648023028a1a240c781a3038e026404d82cf01260e64098851302c601cc22f801e804716e42de829b010e01f40cf8011017e042c01186e514160894911804a8047130c011810500ba11dc61180ed0a2e06f201fc5b9002a004401f80590033006450540598b720a6c043819f04c20ad40c782cb032201f409685d10986148400c8053042a029c05484df08ee042a01fc5b9032216f414d808700fa0a540cf812d04c2005415a8011007e130c01181d702ba145c25684cf1846031201fc011041e1b940618225029d008e0a392eb0209007610882ce802b175c32782b5002200742ea85d10b6a1b8426084bb0006005494a8d9b23da0fd4165800b001a069c2f785590bca20e45c785b302fa03dc28b812b03ae1c2a00ac01d0b6a130400184b501d2193c01f8015081246340118374809f014c06f4023867e120408040158ba2175400886e10b6a12ec290873f0a2e00742608003034e17bc01185590bca0b040e5817d002a4cfa01fc01d0ba2175400886e10b6a130400181e9096a03a401f8059065e069c0c885ef0c1a1794160801501f6109c0274059803a4ba4074403f803a130400184bb0a421cfc0e480238dc216d42f784090bca06c200ec5bb0baa1b8400e81910291) (ReplayFast.packedGroup 5 0x282c00085ef0dba006435d86cf0b7a00340438067069a00441fe801f001600ac01480ae805708d44078065013e07c40ff847700ed00a600091a302b24f444eb400b80060d34000802527621ea43e687cb0fde1f9c014861500164fba014ca690f062e9a012c00127b50036007800d00460a44001813e801b003c011808f05220032005c6ab0015008e034800e803f4efc2838bd2803b0004720401994ba2eec5df8b9b03762ef2007c003272d002618982448007175c0014005a7aa47b2001c0050afa002400185b90b6a18cc72c800f233e0056203802e8007001400a800300120ea46ee401580060024002857d05360a5403e8011068a0e4c12f400d8032130a005c6d10d19000e00480050afa002c3198d330dc213042fe860100060964090802f23da366c94a800d01e2024499f400f9b360cda005c009000a0044007800b002a060c0a5401580220014004800f001615f42608e59066d003e2be8d9b066e18041eb8e588017000c0a58009800a19940028009066a18ca004c0050cca00242dc8019001e004400280090c660db42be862f0bf60c0c98491750b720d342e882b50986007414b808707fa100c08284ad094a07fc0f7880f006a002c00f8053002a010a00fc13d02ad007600480050c660db426184a1001e15f431785fb261216e4130834d056a0a2c00f83f523da4a54256802903ae07dc01a84bf003a06040e790f103c23b3200fc009051601a200ac16b059206d2007c011000a00242be930922ea16e42e88019003e1482004c00500120cd46924009801234940024009800a15f400880090cc6169c2f685eb03ca08fc2ff85fd03f607cc1bd84bd001e01ec29180ab0115003e02681fb0a42137c00a8e1d1b16098c01c4009841a00142be801100121b9425e81a70c4a0dea004c0090322001419883030ba215f415a80110cca4c2400f81d71f920b2405f9295057a10248c685b3001e1d840fc809301ee027405e80ad0369007e0c885bd0a2e1cfc39c800b07da179421085ef00ca053435d818b02f6031c09181c280130014198834d0012108c252851d057a00540c88395072e0b240fc801d01260224070815e802b00940874009800a15f400a83710a424c241c9801f0b66055400480d5252a05cc0d4401fa31a096c6d68408802b0014007c66506f5002e8bb8186800b175c002800b097a000c00a84070031002e00284070322003c005800300fa021c00f833906820a540cd871f1fe2078a00fc005001e002c001808700fa098420381910b7a0ff420180670606175400a8011051603242ac801f0592130c02d810b00aa020c1548023024a02ec0a1860d050e)) (q (ReplayFast.packedGroup 4 0x1400c829b0079001600c800d005e001420188d8800b008c37f800d0afe0012011c02f0dba008a00bd0e921a2404c00490d8802b16e400a400b80024ec2001c00b0006005a005cae70015005e019803d14ae019c2dc86cf0dba1b9401a8001276204940128017277e05b2019c023007900860eb8021006500de0018030804b00044e3401f8032005e00b8013000202940128369023d005e01380170abe154400c85da802f00441a683d70b6a006400b4015803e005201ac18503060a6a013c0610b72175c07c4023824e48d2003c0110006001a00ac3fb0802009c00a4007800e008a007c33d0826003a015c2b10055009e2f280e4800f36a4003859d1b4d001e003802701fe000a013c035004e388a003c0ab000d00d601a8027800e02ac01340358786013492781f303f6373c00083c5059a380c5bb8381074237a4007814107cd009e07f806e800f009c00340338002003a016c013005900c62bf8d70805f006401e4009807615c4000827b0011009e36586bb0bde16e4026824b080e1004013402d83ea00b44eb845d13a100b622f8463178500ae22981bf08a9008e350806b1b961bfc2e093210afa008c06d4029838233ca011c5c30405007e0098401001500660098002801f004c4cd400d8026002e001800f0046023c09389a90522) (ReplayFast.packedGroup 3 0xc81270032000c0038001007a49e40164003803200940098011000a179411a80150bde1b7401b8dcb0dfe1024001809700ba002a003c007002a001c01285e508b2038c11a8013000a006401585ef007a1b7414d80310216040c001802919ce005c0e2800e800f0034009800300120034201802f002600140478007003e006a005c34100390026006802f0b72100c00c8025000a00cc0109329011e244401180130002002c0c8801f004e482c0e980088067006400980cf0043003400c801300060082006c00d003207f4204802587fa00bc00280a28047001485683c521a1002680390b700124322006c4010806))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28077 : (runProg 6 (evenMask 217) (s28077,get4 s28077 0) p28077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h82 h87 h88 h91 h94 h96 h100 h102 h104 h106 h108 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7229 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4834 u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5477 u87 87) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2947 113),Z6472,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z179,Z4142,(R Z7443 u94 94),Z179⟩,⟨Z986,Z4977,Z986,Z986⟩,⟨(R Z2133 u106 106),Z5826,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3165 127),Z6671,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4368 u87 87),Z7745,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1287 u91 91),Z5168,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2362,(R Z6059 u94 94),Z2362,Z2362⟩,⟨Z3376,(R Z6914 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z605,Z4734,Z605,Z605⟩,⟨Z1452,(R Z5323 u87 87),Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z6204 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3641,(R Z7096 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3986,(R Z7251 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z785 79),Z4879,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R Z5517 u91 91),Z1912,Z1912⟩,⟨Z2987,(R Z6520 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z232 65),(R Z4196 u87 87),(R Z7634 u94 94),(R u65 Z232 65)⟩,⟨Z1044,Z5057,Z1044,Z1044⟩,⟨Z2189,Z5883,Z2189,Z2189⟩,⟨(R u118 Z3220 118),Z6738,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4456 u91 91),Z7791,(R u65 Z452 65)⟩,⟨Z1304,Z5204,Z1304,Z1304⟩,⟨(R (R Z2400 u102 102) u106 106),Z6099,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3462,Z6979,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z656 79),(R Z4755 u91 91),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1503 32),(R Z5347 u91 91),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2671 u36 36),(R Z6250 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3690,(R Z7124 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R Z7321 u94 94),(R u65 Z65 65)⟩,⟨Z885,Z4917,Z885,Z885⟩,⟨(R Z1945 u54 54),Z5582,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u63 Z3037 63),Z6558,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z284,(R Z4264 u91 91),(R Z7669 u104 104),Z284⟩,⟨(R u24 Z1087 24),Z5083,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5966,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3255 127),Z6819,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z506,Z4510,Z506,Z506⟩,⟨(R (R Z1340 u82 82) u94 94),Z5230,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u108 Z2492 108),Z6131,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3521,Z7000,Z3521,Z3521⟩⟩,⟨⟨Z702,Z4780,Z702,Z702⟩,⟨Z1525,Z5392,Z1525,Z1525⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6306 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3738,(R Z7155 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,Z7374,(R u65 Z128 65)⟩,⟨Z970,Z4946,Z970,Z970⟩,⟨Z2039,Z5704,Z2039,Z2039⟩,⟨(R u108 Z3111 108),Z6615,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4320 u87 87) u91 91),(R Z7708 u94 94),(R u79 Z335 79)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5106 u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2345,Z6026,Z2345,Z2345⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6890 u94 94),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨(R u32 Z1407 32),(R Z5284 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u113 Z2535 113),Z6167,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,(R (R Z7042 u82 82) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4804 u87 87) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1765,(R Z5430 u87 87),Z1765,Z1765⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6412,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3799,(R (R Z7191 u82 82) u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z7235 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4841,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5484 u87 87),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2956 113),(R Z6494 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z184,Z4158,(R Z7470 u104 104),Z184⟩,⟨Z990,(R Z5025 u102 102),Z990,Z990⟩,⟨(R u42 Z2142 42),Z5834,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3184,Z6698,Z3184,Z3184⟩⟩,⟨⟨(R u1 Z411 1),Z4402,(R Z7751 u104 104),(R u1 Z411 1)⟩,⟨Z1292,Z5182,Z1292,Z1292⟩,⟨(R u42 Z2366 42),Z6067,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3397,Z6922,Z3397,Z3397⟩⟩,⟨⟨(R u108 Z609 108),(R Z4738 u91 91),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1465,Z5328,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z6212 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,Z7106,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3994,(R Z7261 u82 82),Z35⟩,⟨(R u79 Z791 79),Z4892,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1922 u102 102),Z5530,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3002,(R Z6532 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R Z7642 u94 94),(R u65 Z239 65)⟩,⟨Z1057,(R Z5064 u102 102),Z1057,Z1057⟩,⟨(R u108 Z2218 108),Z5923,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3235 63),(R Z6748 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z471,(R Z4468 u91 91),(R Z7800 u104 104),Z471⟩,⟨Z1308,(R (R Z5209 u87 87) u91 91),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R Z6984 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),Z4762,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,(R Z5354 u102 102),Z1507,Z1507⟩,⟨(R u120 Z2680 120),Z6262,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3706,Z7131,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4056,Z7339,(R Z87 u82 82)⟩,⟨Z889,Z4923,Z889,Z889⟩,⟨Z1980,(R (R Z5623 u91 91) u102 102),Z1980,Z1980⟩,⟨(R u127 Z3056 127),Z6567,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z294,(R Z4280 u102 102),Z7682,Z294⟩,⟨(R u118 Z1112 118),(R Z5088 u87 87),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2318,Z5990,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z6828,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4600 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1364 u31 31),(R (R Z5238 u91 91) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2518 49),Z6139,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3546,(R Z7009 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z710,Z4785,Z710,Z710⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5406,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2738 113),Z6326,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3758,Z7167,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z146,Z4116,Z7387,Z146⟩,⟨Z974,Z4951,Z974,Z974⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5795 u102 102),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3119,Z6627,Z3119,Z3119⟩⟩,⟨⟨Z353,(R (R Z4336 u87 87) u102 102),(R (R Z7715 u94 94) u104 104),Z353⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z5121 u91 91),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨Z2350,Z6031,Z2350,Z2350⟩,⟨Z3318,Z6897,Z3318,Z3318⟩⟩,⟨⟨(R Z587 u44 44),Z4688,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1413 32),Z5302,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2540 113),(R Z6182 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,(R Z7047 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z737 15),(R Z4811 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1789 u36 36),(R (R Z5437 u87 87) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),Z6438,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3854,(R (R Z7195 u82 82) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R Z7240 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4848,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1879,(R Z5499 u87 87),Z1879,Z1879⟩,⟨(R u42 Z2968 42),(R Z6503 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z188,Z4176,(R (R Z7581 u94 94) u104 104),Z188⟩,⟨Z1016,Z5032,Z1016,Z1016⟩,⟨(R u42 Z2146 42),Z5858,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3200,Z6708,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z434 65),Z4416,Z7758,(R u65 Z434 65)⟩,⟨Z1296,(R Z5193 u87 87),Z1296,Z1296⟩,⟨Z2378,Z6078,Z2378,Z2378⟩,⟨Z3434,Z6936,Z3434,Z3434⟩⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨Z1491,Z5335,Z1491,Z1491⟩,⟨(R u113 Z2632 113),(R Z6222 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,(R Z7111 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R (R Z7272 u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4897,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1928,(R Z5555 u102 102),Z1928,Z1928⟩,⟨Z3013,Z6540,Z3013,Z3013⟩⟩,⟨⟨Z262,Z4240,Z7648,Z262⟩,⟨(R Z1072 u87 87),Z5072,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u108 Z2274 108),Z5955,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6757 u82 82) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z480,Z4484,Z7814,Z480⟩,⟨Z1318,(R Z5218 u87 87),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6120,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3495,(R Z6989 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨(R u32 Z1511 32),Z5361,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u120 Z2686 120),Z6278,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3716,(R Z7138 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u87 87),(R Z7352 u94 94),(R u1 Z92 1)⟩,⟨Z935,Z4933,Z935,Z935⟩,⟨Z2016,(R Z5643 u91 91),Z2016,Z2016⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩,⟨⟨(R Z298 u102 102),Z4296,(R (R Z7690 u94 94) u104 104),(R Z298 u102 102)⟩,⟨(R u24 Z1133 24),(R Z5094 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2329,Z5999,Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z6847,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4616 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R Z5249 u102 102),Z1397,Z1397⟩,⟨(R u113 Z2527 113),Z6146,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3557,(R Z7016 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z719,Z4791,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5413,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6346,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩,⟨Z3762,(R Z7176 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4124,(R Z7427 u104 104),(R Z165 u36 36)⟩,⟨Z978,(R (R Z4957 u87 87) u102 102),Z978,Z978⟩,⟨(R u42 Z2086 42),(R Z5806 u102 102),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3140 63),(R Z6652 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4350 u87 87),(R Z7727 u94 94),(R u24 Z372 24)⟩,⟨Z1267,Z5134,Z1267,Z1267⟩,⟨(R u42 Z2354 42),Z6038,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3328,(R Z6902 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z591 u44 44),Z4706,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1436,Z5312,Z1436,Z1436⟩,⟨(R u49 Z2545 49),(R (R Z6190 u82 82) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3616,(R Z7057 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z744 79),(R Z4817 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),(R (R Z5442 u87 87) u91 91),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2912,(R Z6452 u94 94),Z2912,Z2912⟩,⟨Z3861,(R Z7215 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R (R Z7245 u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),(R Z4874 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,(R Z5505 u87 87),Z1894,Z1894⟩,⟨(R u42 Z2979 42),(R Z6511 u94 94),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z221 65),Z4188,Z7608,(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),Z5046,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2156 42),Z5865,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u118 Z3211 118),(R Z6720 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4440 u91 91),(R Z7778 u104 104),(R u65 Z446 65)⟩,⟨Z1300,(R Z5199 u102 102),Z1300,Z1300⟩,⟨(R (R Z2396 u102 102) u106 106),Z6088,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3452,Z6972,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z645 79),Z4751,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),(R Z5340 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6232 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3683,(R Z7118 u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R Z7279 u82 82),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4905,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1935,Z5564,Z1935,Z1935⟩,⟨(R Z3017 u106 106),Z6548,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z272,(R Z4256 u87 87),(R Z7660 u104 104),Z272⟩,⟨(R u24 Z1078 24),Z5076,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2278 108),Z5960,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3251 127),Z6775,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z496,Z4498,(R Z7829 u104 104),Z496⟩,⟨(R (R Z1336 u82 82) u94 94),Z5223,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2476 u44 44),(R Z6126 u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3501,(R Z6994 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z694,(R Z4771 u91 91),Z694,Z694⟩,⟨(R u32 Z1515 32),(R Z5385 u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u120 (R u100 Z2692 100) 120),Z6290,(R u120 (R u100 Z2692 100) 120),(R u120 (R u100 Z2692 100) 120)⟩,⟨Z3724,Z7148,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4086 u102 102),Z7359,(R u65 Z117 65)⟩,⟨(R (R Z965 u87 87) u91 91),(R Z4939 u91 91),(R (R Z965 u87 87) u91 91),(R (R Z965 u87 87) u91 91)⟩,⟨(R Z2028 u104 104),Z5683,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3097 u44 44),Z6600,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4308,(R (R Z7698 u94 94) u104 104),(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),(R Z5100 u87 87),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2339,Z6014,Z2339,Z2339⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6873,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4634,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 Z1401 32),(R Z5279 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2531 113),Z6156,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,Z7023,Z3575,Z3575⟩⟩,⟨⟨(R Z723 u94 94),Z4797,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5419 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2797 118),(R Z6406 u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3773,(R (R Z7181 u82 82) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z175,(R Z4132 u87 87),(R Z7436 u94 94),Z175⟩,⟨(R u24 Z982 24),(R Z4964 u87 87),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2125,(R Z5813 u102 102),Z2125,Z2125⟩,⟨(R u127 Z3154 127),Z6662,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4356 u87 87),Z7740,(R Z400 u88 88)⟩,⟨(R Z1282 u91 91),(R Z5160 u102 102),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2358,Z6051,Z2358,Z2358⟩,⟨Z3357,(R Z6908 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z600 108),Z4720,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5318 u87 87) u102 102),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6196 u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3632,Z7067,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),(R Z4826 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1848 100),(R Z5452 u87 87),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2932 49),Z6460,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3868,(R Z7224 u82 82),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7230 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4836 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5479 u87 87) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2952 113),Z6482,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4144,(R Z7446 u104 104),(R u100 Z180 100)⟩,⟨(R u24 Z987 24),(R Z4983 u91 91),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2134 u106 106),Z5827,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4374,Z7747,(R (R Z405 u88 88) u104 104)⟩,⟨Z1288,Z5178,Z1288,Z1288⟩,⟨Z2363,(R Z6060 u94 94),Z2363,Z2363⟩,⟨Z3378,(R Z6916 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z606 108),Z4735,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1453,(R Z5325 u87 87),Z1453,Z1453⟩,⟨Z2594,(R (R Z6208 u82 82) u104 104),Z2594,Z2594⟩,⟨Z3642,Z7097,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3988,(R Z7253 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),Z4881,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R Z5519 u91 91),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,(R Z6522 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),(R Z4204 u91 91),(R Z7635 u94 94),(R u65 Z233 65)⟩,⟨Z1045,(R Z5058 u87 87),Z1045,Z1045⟩,⟨(R Z2212 u44 44),Z5903,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3226 u94 94),(R Z6741 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z455,(R Z4462 u91 91),Z7793,Z455⟩,⟨Z1305,Z5206,Z1305,Z1305⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3463,Z6981,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),Z4756,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1504 32),(R Z5348 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6254,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3691,(R Z7127 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R Z7332 u94 94),(R u65 Z66 65)⟩,⟨Z886,Z4920,Z886,Z886⟩,⟨(R Z1950 u54 54),Z5583,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u127 Z3045 127),Z6559,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z285,Z4266,(R Z7670 u104 104),Z285⟩,⟨(R u24 Z1088 24),Z5084,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5982,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3257 127),(R Z6822 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4512,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1343,Z5231,Z1343,Z1343⟩,⟨(R u108 Z2493 108),Z6132,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3525,Z7001,Z3525,Z3525⟩⟩,⟨⟨Z704,Z4782,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5393,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6310,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3739,(R Z7157 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R Z7379 u104 104),(R u65 Z129 65)⟩,⟨(R u24 Z971 24),Z4947,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2045,(R Z5790 u102 102),Z2045,Z2045⟩,⟨Z3112,Z6616,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R Z4322 u87 87),(R Z7711 u94 94),(R u79 Z341 79)⟩,⟨(R u24 Z1194 24),Z5111,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨(R u127 Z3296 127),Z6891,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z568,Z4676,Z568,Z568⟩,⟨Z1410,Z5286,Z1410,Z1410⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3595,(R Z7043 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),(R Z4805 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R (R Z5431 u87 87) u91 91),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6426,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3823,(R Z7192 u82 82),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R Z7237 u82 82),(R u65 Z19 65)⟩,⟨Z758,Z4843,Z758,Z758⟩,⟨Z1871,(R Z5486 u87 87),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z6495 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4160,(R Z7567 u94 94),(R u100 Z185 100)⟩,⟨Z1004,(R Z5027 u102 102),Z1004,Z1004⟩,⟨(R u42 Z2143 42),Z5853,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3196,Z6699,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),Z4404,(R Z7753 u104 104),(R u1 Z414 1)⟩,⟨Z1293,Z5183,Z1293,Z1293⟩,⟨(R u42 Z2367 42),Z6071,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3418,Z6924,Z3418,Z3418⟩⟩,⟨⟨(R u108 Z610 108),Z4739,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1470 u31 31),(R Z5331 u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2610 49),(R Z6218 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3651,(R Z7107 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,(R (R Z7265 u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4893,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5531,Z1923,Z1923⟩,⟨Z3004,Z6535,Z3004,Z3004⟩⟩,⟨⟨Z247,Z4234,Z7644,Z247⟩,⟨Z1058,Z5068,Z1058,Z1058⟩,⟨(R u108 Z2219 108),Z5931,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3237 63),(R Z6749 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4478 u102 102),(R Z7802 u104 104),(R u42 Z472 42)⟩,⟨Z1311,(R Z5210 u87 87),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R Z6985 u94 94) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨Z1508,Z5355,Z1508,Z1508⟩,⟨(R u100 Z2683 100),(R Z6266 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3707,Z7133,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,Z4058,Z7340,Z88⟩,⟨Z917,(R Z4924 u91 91),Z917,Z917⟩,⟨Z1989,(R Z5628 u91 91),Z1989,Z1989⟩,⟨(R u127 Z3061 127),Z6568,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4282,Z7684,(R Z295 u102 102)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z5089 u87 87) u91 91),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2319,Z5991,Z2319,Z2319⟩,⟨(R u127 Z3261 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4604 u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1366 u31 31),(R Z5243 u91 91),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,Z7010,Z3547,Z3547⟩⟩,⟨⟨Z712,(R Z4786 u91 91),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5408,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6334,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3759,Z7169,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z158,Z4118,Z7392,Z158⟩,⟨(R u24 Z975 24),(R Z4952 u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5802 u102 102),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3124,Z6628,Z3124,Z3124⟩⟩,⟨⟨(R u24 Z365 24),(R Z4338 u87 87),(R (R Z7717 u94 94) u104 104),(R u24 Z365 24)⟩,⟨Z1235,(R Z5126 u91 91),Z1235,Z1235⟩,⟨Z2351,(R Z6034 u82 82),Z2351,Z2351⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R Z588 u44 44),Z4692,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1414,Z5303,Z1414,Z1414⟩,⟨Z2541,(R Z6184 u82 82),Z2541,Z2541⟩,⟨Z3613,(R Z7049 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4812 u87 87),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u100 Z1796 100),(R (R Z5438 u87 87) u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6446,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩,⟨Z3858,(R Z7196 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4868 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1880,(R Z5501 u87 87),Z1880,Z1880⟩,⟨(R u42 Z2971 42),(R Z6504 u94 94),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z194,Z4182,(R Z7587 u94 94),Z194⟩,⟨(R (R Z1017 u82 82) u88 88),Z5042,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u42 Z2153 42),Z5859,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3201 u54 54),Z6713,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4418,Z7765,(R u65 Z437 65)⟩,⟨Z1297,Z5194,Z1297,Z1297⟩,⟨Z2384,Z6079,Z2384,Z2384⟩,⟨Z3437,Z6940,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),Z4747,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5336,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6223 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3672,Z7112,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4016 u102 102),(R (R Z7274 u82 82) u104 104),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4899,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R Z5557 u102 102),Z1929,Z1929⟩,⟨(R Z3014 u106 106),(R Z6544 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z267,Z4250,Z7649,Z267⟩,⟨(R Z1075 u87 87),(R Z5073 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2275 108),Z5956,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3248 127),(R Z6760 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z486,Z4492,(R Z7819 u104 104),Z486⟩,⟨Z1324,(R Z5220 u87 87),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6122,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3496,(R Z6991 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z691,Z4768,Z691,Z691⟩,⟨(R u32 Z1512 32),Z5362,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2688,Z6279,Z2688,Z2688⟩,⟨Z3718,Z7139,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u91 91),Z7354,(R u1 Z104 1)⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R Z2024 u104 104),(R Z5674 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3094 u44 44),Z6587,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z299 u102 102),Z4298,(R Z7691 u94 94),(R Z299 u102 102)⟩,⟨(R u24 Z1135 24),(R Z5096 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2330,Z6000,Z2330,Z2330⟩,⟨(R u63 Z3267 63),(R Z6849 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4620 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,Z5254,Z1398,Z1398⟩,⟨(R u113 Z2528 113),Z6147,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,(R Z7018 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R Z720 u94 94),Z4793,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5414,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6347,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,⟨Z3763,(R (R Z7177 u82 82) u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4126,Z7430,(R Z167 u36 36)⟩,⟨Z979,(R Z4958 u87 87),Z979,Z979⟩,⟨Z2109,(R Z5807 u102 102),Z2109,Z2109⟩,⟨(R u127 Z3151 127),Z6658,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z375,(R Z4352 u87 87),(R Z7729 u94 94),Z375⟩,⟨Z1268,Z5137,Z1268,Z1268⟩,⟨(R u42 Z2355 42),Z6042,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3351,(R Z6905 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z593,Z4708,Z593,Z593⟩,⟨Z1440,(R Z5313 u87 87),Z1440,Z1440⟩,⟨(R u49 Z2549 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3618,Z7058,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),Z4822,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R (R Z5445 u87 87) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2920 49),Z6454,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3863,(R (R Z7216 u82 82) u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,(R (R Z7247 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4875 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1896,(R Z5508 u87 87),Z1896,Z1896⟩,⟨(R u42 Z2981 42),(R Z6512 u94 94),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z225 65),Z4190,(R Z7614 u104 104),(R u65 Z225 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5047,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u42 Z2157 42) u44 44),Z5868,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u118 Z3214 118),Z6721,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4448 u91 91),(R Z7781 u104 104),(R u65 Z447 65)⟩,⟨Z1301,Z5200,Z1301,Z1301⟩,⟨(R Z2397 u106 106),Z6091,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),Z4752,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5343 u91 91) u102 102),Z1499,Z1499⟩,⟨Z2645,Z6234,Z2645,Z2645⟩,⟨Z3684,(R Z7120 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R Z7287 u82 82),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4906 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨Z275,Z4258,Z7663,Z275⟩,⟨(R u24 Z1079 24),(R Z5079 u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5962 u82 82),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3252 127),Z6776,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z497,Z4500,(R Z7831 u104 104),Z497⟩,⟨(R Z1337 u94 94),(R Z5226 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2477 u44 44),(R Z6127 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩,⟨⟨Z695,Z4772,Z695,Z695⟩,⟨(R u32 Z1516 32),(R Z5386 u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u100 Z2693 100),Z6291,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3733,Z7151,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4088 u102 102),Z7361,(R u65 Z118 65)⟩,⟨(R Z966 u87 87),Z4940,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2029,Z5693,Z2029,Z2029⟩,⟨(R u108 Z3100 108),(R Z6604 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4310,(R Z7701 u94 94),(R u15 Z320 15)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5101 u87 87),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2342,Z6015,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6878,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4636,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z5280 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3577,Z7033,Z3577,Z3577⟩⟩,⟨⟨(R u15 Z726 15),Z4798,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5422 u87 87) u102 102),Z1712,Z1712⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6408 u94 94),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3774,(R Z7184 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4134,(R (R Z7437 u94 94) u104 104),(R u100 Z176 100)⟩,⟨(R u24 Z983 24),(R Z4965 u87 87),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2128,(R Z5816 u102 102),Z2128,Z2128⟩,⟨(R u127 Z3162 127),Z6663,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4362 u87 87),(R Z7741 u104 104),(R Z401 u104 104)⟩,⟨(R Z1283 u91 91),(R Z5161 u102 102),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨(R u42 Z2359 42),Z6054,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3359,(R Z6909 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z601 108),Z4730,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5319 u87 87),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u113 Z2569 113),(R Z6199 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3633,(R Z7071 u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4829 u91 91) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5453 u87 87),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2940 113),(R Z6466 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3873,(R Z7226 u82 82),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R (R Z7231 u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R Z4837 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1860 100),(R (R Z5480 u87 87) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2953 113),Z6490,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4154 u102 102),Z7452,(R u100 Z182 100)⟩,⟨(R u24 Z988 24),(R Z4989 u91 91),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨Z3177,Z6691,Z3177,Z3177⟩⟩,⟨⟨Z406,Z4376,(R Z7748 u104 104),Z406⟩,⟨Z1289,Z5179,Z1289,Z1289⟩,⟨Z2364,Z6062,Z2364,Z2364⟩,⟨Z3380,Z6920,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z607 108),(R Z4736 u87 87),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1454,(R Z5326 u87 87),Z1454,Z1454⟩,⟨(R u49 Z2596 49),(R Z6210 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3644,(R Z7100 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3990 u87 87),(R Z7254 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z4882,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R Z5523 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2995,(R Z6530 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z237 65),Z4206,(R (R Z7636 u94 94) u104 104),(R u65 Z237 65)⟩,⟨Z1046,(R Z5060 u91 91),Z1046,Z1046⟩,⟨(R Z2214 u44 44),(R Z5911 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3232 63),Z6742,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,(R Z4464 u91 91),(R Z7797 u104 104),Z459⟩,⟨Z1306,Z5207,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6102 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R Z6982 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R Z4759 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1505,(R Z5350 u91 91),Z1505,Z1505⟩,⟨(R (R Z2673 u36 36) u56 56),Z6256,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3694,Z7129,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,Z7333,(R u65 Z68 65)⟩,⟨Z887,Z4921,Z887,Z887⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u127 Z3049 127),Z6560,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z287,Z4268,(R Z7672 u104 104),Z287⟩,⟨(R u24 Z1090 24),Z5086,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2300,Z5984,Z2300,Z2300⟩,⟨(R u127 Z3258 127),Z6825,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4592 u102 102),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨(R Z2504 u104 104),Z6135,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3536,(R Z7002 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z706,Z4783,Z706,Z706⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5395,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6311,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3741,Z7159,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R Z7380 u104 104),(R u65 Z130 65)⟩,⟨Z972,Z4948,Z972,Z972⟩,⟨(R (R Z2051 u36 36) u56 56),(R Z5792 u102 102),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R u108 Z3113 108),Z6619,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4324 u87 87),(R (R Z7712 u94 94) u104 104),(R u79 Z344 79)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5113,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6892,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨(R u32 Z1411 32),Z5299,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2537 113),(R Z6170 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3596,(R Z7045 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z734 15),(R Z4808 u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5434 u87 87) u91 91) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6434,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3830,(R Z7193 u82 82),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R Z7238 u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4845,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,(R Z5487 u87 87),Z1873,Z1873⟩,⟨Z2961,(R Z6496 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u100 Z186 100),Z4170,(R Z7571 u104 104),(R u100 Z186 100)⟩,⟨Z1005,(R Z5028 u102 102),Z1005,Z1005⟩,⟨(R u42 Z2144 42),Z5855,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3198 u54 54),Z6700,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z4408,Z7755,(R u1 Z415 1)⟩,⟨Z1294,Z5186,Z1294,Z1294⟩,⟨Z2368,Z6072,Z2368,Z2368⟩,⟨Z3432,(R Z6925 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u108 Z611 108),(R Z4742 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1471 u31 31),Z5332,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2622 113),(R Z6219 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3661,Z7108,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u91 91),(R Z7269 u82 82),(R u1 Z37 1)⟩,⟨(R Z810 u96 96),Z4894,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1925,(R Z5553 u102 102),Z1925,Z1925⟩,⟨Z3006,Z6536,Z3006,Z3006⟩⟩,⟨⟨Z251,Z4236,(R Z7645 u104 104),Z251⟩,⟨(R Z1070 u87 87),Z5069,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2241,Z5939,Z2241,Z2241⟩,⟨(R u63 Z3239 63),(R Z6752 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4480 u102 102),Z7804,(R u42 Z475 42)⟩,⟨Z1314,(R (R Z5213 u87 87) u102 102),Z1314,Z1314⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6110,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3491,(R Z6986 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z688,Z4764,Z688,Z688⟩,⟨Z1509,Z5358,Z1509,Z1509⟩,⟨(R u120 Z2684 120),Z6270,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3710,Z7134,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R Z7345 u94 94),(R u1 Z90 1)⟩,⟨Z922,(R Z4928 u102 102),Z922,Z922⟩,⟨Z2001,(R Z5638 u91 91),Z2001,Z2001⟩,⟨(R Z3068 u91 91),Z6571,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨(R Z296 u102 102),Z4284,Z7686,(R Z296 u102 102)⟩,⟨(R u24 Z1130 24),(R Z5090 u87 87),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2321,Z5992,Z2321,Z2321⟩,⟨(R u127 Z3263 127),(R Z6835 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,(R Z4606 u102 102),Z512,Z512⟩,⟨Z1394,(R Z5245 u91 91),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6142 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,Z7012,Z3553,Z3553⟩⟩,⟨⟨Z715,Z4787,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5410,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6335,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3760,Z7171,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,Z4120,(R Z7412 u94 94),Z162⟩,⟨(R u24 Z976 24),(R (R Z4953 u87 87) u91 91),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2083,(R Z5803 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z6632 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,(R Z4340 u87 87),(R Z7719 u94 94),Z366⟩,⟨Z1236,(R Z5129 u102 102),Z1236,Z1236⟩,⟨Z2352,(R Z6035 u82 82),Z2352,Z2352⟩,⟨Z3320,Z6900,Z3320,Z3320⟩⟩,⟨⟨(R Z589 u44 44),Z4696,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1434,Z5308,Z1434,Z1434⟩,⟨(R u49 Z2543 49),(R Z6186 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R Z7050 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z742 79),(R Z4813 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1798 100),(R (R Z5439 u87 87) u91 91),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6447,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩,⟨Z3859,(R Z7199 u82 82),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R (R Z7242 u82 82) u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4871 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1892,(R Z5502 u87 87),Z1892,Z1892⟩,⟨(R u42 Z2977 42),(R (R Z6507 u94 94) u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z201 1),Z4184,(R Z7590 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5043,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u42 Z2154 42),Z5862,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3202 u54 54),(R Z6714 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4422 u91 91),Z7767,(R u65 Z440 65)⟩,⟨Z1298,(R Z5195 u91 91),Z1298,Z1298⟩,⟨Z2390,Z6086,Z2390,Z2390⟩,⟨Z3439,Z6945,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),Z4749,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5338,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3680,Z7114,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R (R Z7275 u82 82) u104 104),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4900,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R Z5558 u102 102),Z1931,Z1931⟩,⟨(R Z3015 u106 106),Z6546,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z268,Z4252,Z7651,Z268⟩,⟨Z1076,Z5074,Z1076,Z1076⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5958,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3249 127),(R Z6761 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z488,Z4494,(R Z7822 u104 104),Z488⟩,⟨Z1330,(R Z5221 u87 87),Z1330,Z1330⟩,⟨Z2454,Z6123,Z2454,Z2454⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩,⟨⟨Z692,(R Z4769 u87 87),Z692,Z692⟩,⟨(R u32 Z1513 32),(R Z5382 u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u120 (R u100 Z2690 100) 120),Z6280,(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,⟨Z3719,(R Z7145 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4074,(R Z7355 u104 104),(R u65 Z115 65)⟩,⟨Z953,(R Z4937 u87 87),Z953,Z953⟩,⟨(R Z2025 u104 104),(R Z5676 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3095 u44 44),Z6588,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z300,Z4300,(R Z7693 u94 94),Z300⟩,⟨(R Z1155 u31 31),(R Z5097 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2331,Z6006,Z2331,Z2331⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6865 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4628,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1399 32),Z5257,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2529 113),Z6148,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3566,(R Z7019 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R Z721 u94 94),Z4794,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5417,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u118 Z2792 118) 120),Z6402,(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩,⟨Z3764,(R Z7178 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z172,Z4128,(R Z7434 u94 94),Z172⟩,⟨Z980,(R Z4961 u87 87),Z980,Z980⟩,⟨Z2121,(R Z5810 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3152 127),Z6659,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z380,(R Z4354 u87 87),(R Z7734 u104 104),Z380⟩,⟨Z1271,(R Z5157 u102 102),Z1271,Z1271⟩,⟨Z2356,Z6043,Z2356,Z2356⟩,⟨Z3352,(R (R Z6906 u82 82) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z595 108),Z4714,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5314 u87 87) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u49 Z2550 49),(R Z6194 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3619,(R Z7061 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z4824,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5446 u87 87),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2921 49),Z6456,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3864,(R Z7217 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R Z7249 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4877,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R Z5509 u91 91),Z1897,Z1897⟩,⟨(R u42 Z2982 42),(R Z6518 u94 94),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R u65 Z226 65),Z4192,Z7631,(R u65 Z226 65)⟩,⟨Z1023,Z5050,Z1023,Z1023⟩,⟨(R (R u42 Z2158 42) u44 44),Z5871,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨Z3215,Z6727,Z3215,Z3215⟩⟩,⟨⟨(R u65 Z449 65),(R Z4452 u91 91),Z7783,(R u65 Z449 65)⟩,⟨Z1302,Z5202,Z1302,Z1302⟩,⟨(R Z2398 u102 102),Z6092,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3458,(R Z6975 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),(R Z4753 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1501 32),(R Z5344 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨Z3686,(R (R Z7121 u94 94) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R Z7291 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1939,Z5575,Z1939,Z1939⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z276,Z4260,Z7666,Z276⟩,⟨Z1081,Z5080,Z1081,Z1081⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5963 u82 82),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3253 127),(R Z6782 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z499,Z4506,Z7839,Z499⟩,⟨(R Z1338 u82 82),Z5227,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2478,(R Z6128 u94 94),Z2478,Z2478⟩,⟨Z3506,Z6997,Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z4775 u102 102),Z696,Z696⟩,⟨Z1517,(R Z5388 u102 102),Z1517,Z1517⟩,⟨Z2700,Z6292,Z2700,Z2700⟩,⟨Z3735,(R Z7152 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R Z7363 u104 104),(R u65 Z126 65)⟩,⟨(R Z967 u91 91),(R Z4943 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2032,Z5694,Z2032,Z2032⟩,⟨Z3101,Z6607,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),Z4312,(R (R Z7705 u94 94) u104 104),(R u79 Z328 79)⟩,⟨(R u24 Z1188 24),(R Z5102 u91 91),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2343,Z6016,Z2343,Z2343⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6880,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1405 32),(R Z5281 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u113 Z2533 113),Z6160,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R Z7040 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R Z4799 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u36 36),(R Z5427 u87 87),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2806,Z6410,Z2806,Z2806⟩,⟨Z3793,(R Z7185 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4138 u91 91),(R Z7440 u94 94),(R u100 Z177 100)⟩,⟨Z984,(R Z4966 u91 91),Z984,Z984⟩,⟨(R Z2130 u106 106),Z5823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),Z6664,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4364 u87 87),Z7742,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1285 u91 91),(R Z5164 u102 102),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R u42 Z2360 42),Z6056,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3373,(R (R Z6910 u82 82) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨(R Z1446 u96 96),(R Z5321 u87 87),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6200 u82 82),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3635,Z7074,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z750 79),(R Z4830 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5473 u87 87) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2943 113),(R Z6468 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3874,(R (R Z7227 u82 82) u94 94),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R Z7234 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4840 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5482 u87 87),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2955 113),Z6492,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4156 u102 102),Z7464,(R u100 Z183 100)⟩,⟨(R u24 Z989 24),(R Z5023 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2141 42),Z5833,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3183,Z6692,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z408 1),(R Z4386 u102 102),(R Z7750 u104 104),(R u1 Z408 1)⟩,⟨Z1290,Z5181,Z1290,Z1290⟩,⟨(R u42 Z2365 42),Z6063,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3395,(R Z6921 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z608,Z4737,Z608,Z608⟩,⟨Z1457,(R Z5327 u91 91),Z1457,Z1457⟩,⟨(R u49 Z2597 49),(R Z6211 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3645,Z7104,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u87 87),(R Z7256 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z4890,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z5528,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2998,(R Z6531 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z238 65),Z4224,(R Z7640 u94 94),(R u65 Z238 65)⟩,⟨Z1048,Z5061,Z1048,Z1048⟩,⟨(R u108 Z2217 108),Z5915,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3233 63),Z6747,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4466 u91 91),(R Z7799 u104 104),(R u42 Z463 42)⟩,⟨Z1307,(R Z5208 u87 87),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6103 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R Z6983 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),Z4760,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,(R Z5351 u91 91),Z1506,Z1506⟩,⟨(R u120 (R u100 Z2679 100) 120),Z6258,(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3696,(R Z7130 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R Z7336 u104 104),(R u65 Z70 65)⟩,⟨Z888,(R Z4922 u87 87),Z888,Z888⟩,⟨Z1978,(R (R Z5621 u91 91) u102 102),Z1978,Z1978⟩,⟨(R u127 Z3050 127),Z6566,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z290,(R Z4278 u102 102),Z7677,Z290⟩,⟨Z1093,Z5087,Z1093,Z1093⟩,⟨Z2312,(R Z5986 u94 94),Z2312,Z2312⟩,⟨(R u127 Z3259 127),Z6826,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4598 u102 102),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1363 u31 31),Z5234,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3540,Z7008,Z3540,Z3540⟩⟩,⟨⟨Z708,(R Z4784 u87 87),Z708,Z708⟩,⟨(R u32 (R u24 Z1620 24) 32),Z5404,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6319,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3756,Z7162,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4114,(R Z7382 u104 104),Z141⟩,⟨Z973,Z4950,Z973,Z973⟩,⟨(R Z2052 u36 36),(R Z5794 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u108 Z3117 108),Z6620,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4334 u87 87) u102 102),(R (R Z7714 u94 94) u104 104),(R Z349 u87 87)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5114,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u42 Z2349 42),Z6030,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3317,(R Z6894 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z586,Z4680,Z586,Z586⟩,⟨(R u32 Z1412 32),Z5301,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2538 113),(R Z6174 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3598,(R (R Z7046 u82 82) u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z735 15),(R Z4809 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),(R (R Z5435 u87 87) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),Z6436,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3847,(R Z7194 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R Z7239 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4847,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1874,(R Z5495 u87 87),Z1874,Z1874⟩,⟨Z2965,(R Z6502 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u100 Z187 100),Z4172,Z7577,(R u100 Z187 100)⟩,⟨Z1006,Z5030,Z1006,Z1006⟩,⟨(R u42 Z2145 42),Z5856,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3199 u54 54),Z6707,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4414,Z7756,(R u1 Z426 1)⟩,⟨Z1295,Z5189,Z1295,Z1295⟩,⟨Z2377,(R Z6076 u104 104),Z2377,Z2377⟩,⟨Z3433,(R Z6935 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z612,Z4743,Z612,Z612⟩,⟨Z1490,Z5334,Z1490,Z1490⟩,⟨(R u113 Z2624 113),(R Z6220 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3663,Z7110,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4000 u91 91),(R Z7271 u82 82),(R u1 Z38 1)⟩,⟨Z811,Z4896,Z811,Z811⟩,⟨Z1926,(R Z5554 u102 102),Z1926,Z1926⟩,⟨(R Z3012 u106 106),Z6539,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z261,Z4238,Z7646,Z261⟩,⟨(R Z1071 u87 87),Z5071,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5951,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3242 63),(R (R Z6753 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4482,Z7807,(R u42 Z478 42)⟩,⟨Z1317,(R Z5214 u87 87),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6118,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3493,(R Z6988 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z689,Z4766,Z689,Z689⟩,⟨Z1510,Z5359,Z1510,Z1510⟩,⟨(R u120 (R u100 Z2685 100) 120),Z6272,(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩,⟨Z3715,Z7136,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4062 u87 87),(R (R Z7346 u94 94) u104 104),(R u1 Z91 1)⟩,⟨Z934,Z4932,Z934,Z934⟩,⟨Z2002,(R Z5639 u91 91),Z2002,Z2002⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R Z297 u102 102),Z4294,(R Z7689 u94 94),(R Z297 u102 102)⟩,⟨(R u24 Z1132 24),(R (R Z5093 u87 87) u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2326,Z5996,Z2326,Z2326⟩,⟨Z3264,Z6842,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z517 15),(R Z4608 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1395 32),(R Z5246 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2526 113),(R Z6144 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3555,Z7015,Z3555,Z3555⟩⟩,⟨⟨(R Z718 u94 94),(R Z4790 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6338,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,⟨Z3761,(R Z7173 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z7423 u94 94),(R Z164 u36 36)⟩,⟨(R u24 Z977 24),(R Z4954 u87 87),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2084 42),(R Z5805 u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3128 63),(R Z6640 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4348 u87 87),(R Z7722 u94 94),(R u24 Z369 24)⟩,⟨Z1260,Z5132,Z1260,Z1260⟩,⟨(R u42 Z2353 42),(R Z6036 u82 82),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3325,(R Z6901 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z590 u44 44),Z4704,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1435,Z5309,Z1435,Z1435⟩,⟨(R u49 Z2544 49),(R Z6188 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,(R Z7052 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z743 79),Z4814,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),(R (R Z5441 u87 87) u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z6448,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩,⟨Z3860,(R Z7201 u82 82),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R (R Z7244 u82 82) u94 94),(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4872 u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1893,(R Z5504 u87 87),Z1893,Z1893⟩,⟨Z2978,(R Z6510 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),Z4186,Z7596,(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5045,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2155 42),Z5864,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3203 u54 54),Z6719,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4436 u91 91) u102 102),(R Z7769 u104 104),(R u65 Z441 65)⟩,⟨Z1299,Z5196,Z1299,Z1299⟩,⟨(R (R Z2395 u102 102) u106 106),Z6087,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3451,(R Z6971 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),Z4750,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),Z5339,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2635 113),(R Z6231 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3682,Z7117,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R (R Z7277 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4903,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,Z5562,Z1933,Z1933⟩,⟨(R Z3016 u106 106),Z6547,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z270,(R Z4254 u87 87),Z7656,Z270⟩,⟨(R u24 Z1077 24),(R Z5075 u91 91),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5959,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3250 127),Z6767,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z491,Z4496,(R Z7827 u104 104),Z491⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5222 u91 91),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2475 u44 44),Z6124,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3500,Z6993,Z3500,Z3500⟩⟩,⟨⟨Z693,Z4770,Z693,Z693⟩,⟨(R u32 Z1514 32),(R Z5384 u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u120 Z2691 120),Z6282,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3722,Z7146,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4076,Z7356,(R u65 Z116 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4938,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2027 u104 104),(R Z5679 u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3096 u44 44),Z6599,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4306,(R Z7696 u94 94),(R u15 Z308 15)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5098 u87 87),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2338,Z6008,Z2338,Z2338⟩,⟨(R u63 Z3270 63),(R Z6868 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4632,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u32 Z1400 32),(R Z5277 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3572,(R Z7021 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z722 u94 94),Z4795,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5418 u87 87) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u118 Z2794 118) 120),Z6404,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩,⟨Z3765,(R Z7180 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4130 u87 87),(R Z7435 u94 94),(R u100 Z174 100)⟩,⟨(R u24 Z981 24),(R Z4962 u87 87),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2122,(R Z5812 u102 102),Z2122,Z2122⟩,⟨(R u127 Z3153 127),Z6660,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z390,(R Z4355 u87 87),Z7735,Z390⟩,⟨Z1280,(R Z5159 u102 102),Z1280,Z1280⟩,⟨Z2357,Z6050,Z2357,Z2357⟩,⟨Z3353,(R Z6907 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z599,Z4716,Z599,Z599⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5315 u87 87),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6195 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3620,Z7062,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z4825,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1847 100),(R Z5450 u87 87),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2930 49),Z6458,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3866,(R (R Z7220 u82 82) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R (R Z7250 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4878,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1911,(R (R Z5512 u91 91) u102 102),Z1911,Z1911⟩,⟨(R u42 Z2984 42),(R Z6519 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4194 u87 87),(R Z7633 u94 94),(R u65 Z227 65)⟩,⟨Z1038,Z5053,Z1038,Z1038⟩,⟨(R (R u42 Z2159 42) u44 44),Z5879,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u118 Z3217 118),(R Z6731 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4454 u91 91),Z7786,(R u65 Z450 65)⟩,⟨Z1303,Z5203,Z1303,Z1303⟩,⟨(R (R Z2399 u102 102) u106 106),Z6098,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3460,Z6978,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),Z4754,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1502 32),(R Z5346 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6246,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3689,(R Z7122 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R Z7296 u94 94),(R u65 Z63 65)⟩,⟨Z875,Z4916,Z875,Z875⟩,⟨Z1942,Z5577,Z1942,Z1942⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z281,(R Z4262 u91 91),(R Z7667 u104 104),Z281⟩,⟨Z1084,Z5082,Z1084,Z1084⟩,⟨(R u108 Z2287 108),(R Z5964 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3254 127),(R Z6818 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z502,Z4508,Z7841,Z502⟩,⟨(R (R Z1339 u82 82) u94 94),Z5229,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2479 u44 44),Z6130,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3517,Z6998,Z3517,Z3517⟩⟩,⟨⟨Z697,Z4776,Z697,Z697⟩,⟨Z1519,(R Z5389 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2719 49),Z6302,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3737,(R Z7154 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R Z7370 u104 104),(R u65 Z127 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4944,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2034,Z5700,Z2034,Z2034⟩,⟨(R u108 Z3109 108),Z6608,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4316 u87 87),(R Z7706 u94 94),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5103,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2344,Z6019,Z2344,Z2344⟩,⟨(R u127 Z3293 127),(R Z6884 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z562 u91 91),Z4646,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u32 Z1406 32),(R Z5283 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u113 Z2534 113),Z6166,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R Z7041 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z728 15),(R Z4801 u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5429 u87 87),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),Z6411,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R Z7190 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z178,(R Z4140 u91 91),(R Z7441 u94 94),Z178⟩,⟨Z985,Z4971,Z985,Z985⟩,⟨(R Z2131 u106 106),Z5824,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),Z6670,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4366 u87 87),Z7744,(R (R Z403 u88 88) u104 104)⟩,⟨Z1286,Z5166,Z1286,Z1286⟩,⟨(R u42 Z2361 42),(R Z6058 u94 94),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3375,(R Z6911 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z604 108),Z4733,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1447,(R Z5322 u87 87),Z1447,Z1447⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6203 u82 82),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3639,(R Z7075 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R Z4832 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1854 100),(R (R Z5476 u87 87) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2946 113),Z6470,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3875,(R Z7228 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28077 ok28077)
