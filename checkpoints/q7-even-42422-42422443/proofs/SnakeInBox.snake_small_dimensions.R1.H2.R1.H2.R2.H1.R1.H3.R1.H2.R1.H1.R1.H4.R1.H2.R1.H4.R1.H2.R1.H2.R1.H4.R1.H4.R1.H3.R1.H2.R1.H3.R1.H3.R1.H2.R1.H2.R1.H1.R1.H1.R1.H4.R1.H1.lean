import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s25181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061338670) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 138551351017536) (lf 15503646887) (lf 15503646887)) (node (lf 48933972369477) (lf 1004410481660166204) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754200477912) (lf 7969741127546529169444) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 11476770955) (lf 119857706909780) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 1008923977697722454) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 1062926485121237000) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 7748542331546732412970) (lf 8658034753) (lf 8658034753))) (node (node (lf 85771907383428) (lf 1080973871396290576) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 122610311200776) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 7748299120674179547148) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 7748542346939895201862) (lf 3424567) (lf 3424567))) (node (node (lf 8117288054694580748428) (lf 14362001452) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 909832139095752740) (lf 6107553867) (lf 6107553867)) (node (lf 131957302051044) (lf 8117513225325939146764) (lf 131957302051044) (lf 131957302051044)) (lf 3416479))) (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 15033172052) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 107764958167108) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 7231970443788607258660) (lf 16846250203) (lf 16846250203))) (node (node (lf 702640716170477700) (lf 1080987068958376032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418983) (lf 9298239990318203011150) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321749) (lf 846766893925957640) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 846777891995222072) (lf 3187075) (lf 3187075))) (node (node (lf 14563942549) (lf 9150548910053085855760) (lf 14563942549) (lf 14563942549)) (node (lf 11806208975238779568160) (lf 1004410478438940684) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 990907373722501202) (lf 3293509) (lf 3293509))) (node (node (lf 1269903) (lf 1008911876090232876) (lf 1269903) (lf 1269903)) (node (lf 614413) (lf 860290894061338662) (lf 614413) (lf 614413)) (node (lf 16040714415) (lf 8707601874500905631764) (lf 16040714415) (lf 16040714415)) (lf 878307490117713936))) (node (node (node (lf 4630814725) (lf 1080966176089964602) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 1004423676739420234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606910140) (lf 909817291662245924) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13892706439) (lf 927820693310373904) (lf 13892706439) (lf 13892706439)) (node (lf 2039993) (lf 9298276025712291807322) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 882806686598234120) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293461) (lf 8707836081472738623544) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 1004400583371014164) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 765688909446594572) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 10805813393) (lf 1080987063388209196) (lf 10805813393) (lf 10805813393)) (node (lf 7315628045) (lf 860290894329774122) (lf 7315628045) (lf 7315628045)) (node (lf 1126035163082014898) (lf 8117396136133673811988) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 819744752848519196))) (node (node (node (lf 11208417415) (lf 119860190797914) (lf 11208417415) (lf 11208417415)) (node (lf 1974447) (lf 8265069192104676802624) (lf 1974447) (lf 1974447)) (node (lf 16711885001) (lf 129755190755432) (lf 16711885001) (lf 16711885001)) (node (lf 2056415) (lf 8117450189224807006246) (lf 2056415) (lf 2056415))) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 122606686879752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 945866977925742600) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260711) (lf 972880880585080892) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 981870486714220572) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 105013293416468) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 7969840193544191967244) (lf 15906726059) (lf 15906726059)) (lf 3309929)) (node (node (lf 1466531) (lf 13423263798) (lf 1466531) (lf 1466531)) (node (lf 7583948817) (lf 972882534818578482) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 8707754996888236507156) (lf 16712130743) (lf 16712130743)) (lf 1335340)))) (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (node (lf 1515687) (lf 16107765872) (lf 1515687) (lf 1515687)) (node (lf 6241820755) (lf 990896933999181884) (lf 6241820755) (lf 6241820755)) (node (lf 140754200232120) (lf 7231889378995314442276) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11476885643) (lf 136347495596067) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1080987069293920352) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 801722100888010760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 8707836073776157229098) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237127) (lf 8043708236831480463376) (lf 1237127) (lf 1237127)) (node (lf 1135012671898730652) (lf 860268902083624972) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 1062958370959196230) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615890572) (lf 16643981356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 972882533879054372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 972854492306014220) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 1597587) (lf 927848737836482614) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 123159664394326) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 909835989198389318) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 8117414159328276348964) (lf 8389501021) (lf 8389501021))) (node (node (lf 85771571798148) (lf 1117024662070427760) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361651925142) (lf 1080983764853276756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 990882084149297160) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 7969876246530466807864) (lf 3285391) (lf 3285391))) (node (node (lf 118757994446996) (lf 9150593946049359642640) (lf 118757994446996) (lf 118757994446996)) (node (lf 11806492703664705568800) (lf 972882532268441612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 7453232280287582666764) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 1564823) (lf 136352864600108) (lf 1564823) (lf 1564823)) (node (lf 7315628107) (lf 891817740720455718) (lf 7315628107) (lf 7315628107)) (node (lf 16175194349) (lf 7748380189865518874644) (lf 16175194349) (lf 16175194349)) (lf 927848735286345744))) (node (node (node (lf 11074183301) (lf 105564055699520) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 8265006138411358617658) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882133) (lf 1062972121162809418) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060608667254972) (lf 972867686445547556) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1140973581) (lf 1116971880478507024) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 9298276037806919712880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1062950674377408520) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7969876248729490063420) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 136349911810076) (lf 14698373275) (lf 14698373275)) (node (lf 125357748953282) (lf 882810540257738772) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282196226605860044900) (lf 6936804511016068513804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408225)) (node (node (lf 1581217) (lf 1135039055815114796) (lf 1581217) (lf 1581217)) (node (lf 113813078204559) (lf 909832139498405930) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121000021) (lf 7453331363877431509012) (lf 8121000021) (lf 8121000021)) (lf 927848736091652124))) (node (node (node (lf 1188959098322862084) (lf 136352865214584) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974465) (lf 9150593972437638709312) (lf 1974465) (lf 1974465)) (node (lf 67626072694859) (lf 747674506507681800) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023615) (lf 6936777505910978658346) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 8264979093723850162192) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 105015977410568) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 990907372917112840) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 7748542345840383574084) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230797) (lf 1134992876326518812) (lf 121506572230797) (lf 121506572230797)) (node (lf 7896134315035445444742) (lf 1004393987374891044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 7305793435686459179020) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 105565599039546) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7584096273) (lf 1062954527366152242) (lf 7584096273) (lf 7584096273)) (node (lf 16577781943) (lf 7969939277134040809492) (lf 16577781943) (lf 16577781943)) (lf 102265520603180)))) (node (node (node (node (lf 1138821) (lf 14631067738) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 117661569302606) (lf 32438747504683) (lf 32438747504683)) (node (lf 5704933397) (lf 891820491177246788) (lf 5704933397) (lf 5704933397)) (node (lf 8255332411) (lf 765702103586127908) (lf 8255332411) (lf 8255332411))) (node (node (lf 1155085) (lf 1135024766928781398) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 1135039060915486832) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 891794094777597960) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018097) (lf 7969822200036403380274) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429642899) (lf 9298086833846011674640) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 860278797688422412) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 6936714439023520940044) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 972888577166475338) (lf 3408193) (lf 3408193))) (node (node (lf 221199) (lf 1008906378532012076) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 105014367158308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 1062926485121990668) (lf 7449731119) (lf 7449731119)) (lf 10939293740))) (node (node (node (lf 1409359877) (lf 864793393975787578) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 131956025983066) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 1004421477447696454) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180253) (lf 7748515306650433257508) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301985295) (lf 6862891436130552741904) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 1117015860944044116) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 846770192460890120) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 7748524324844804292664) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 9298275985030361579536) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 122604942589964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129757741613220) (lf 6567806579146423091212) (lf 129757741613220) (lf 129757741613220)) (lf 3293523)) (node (node (lf 8191210140627507527822) (lf 1135020364117164076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 892997) (lf 972882534013272102) (lf 892997) (lf 892997)) (node (lf 942163) (lf 8707628896098669903892) (lf 942163) (lf 942163)) (lf 1008895936393117712))) (node (node (node (lf 1105927) (lf 1080969474624847936) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 9150593969139103825978) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509769) (lf 115461539561554) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457138689183988937637950) (lf 1062939679261524004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715085) (lf 9150368766067990708240) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 122604941836296) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 945859281344233480) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 8707755018878469062716) (lf 3178789) (lf 3178789))) (node (node (lf 51129237020685) (lf 900825489059872796) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357547602052) (lf 909832138022010900) (lf 125357547602052) (lf 125357547602052)) (node (lf 1621361844068098148) (lf 7748461250260765179916) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3539297)) (node (node (lf 1335331) (lf 123156980039726) (lf 1335331) (lf 1335331)) (node (lf 1071978770998050958) (lf 1062954526829281322) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023543) (lf 846758100785922068) (lf 2023543) (lf 2023543)) (lf 1008895937198424092))) (node (node (node (lf 145136608681990) (lf 981897981551394894) (lf 145136608681990) (lf 145136608681990)) (node (lf 1466419) (lf 113263120121934) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 846753699786227720) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 7231970447087142141994) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1243008891726479364) (lf 7600923328666862616592) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738221912093) (lf 122608834625544) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 1062970465587003400) (lf 876647) (lf 876647)) (node (lf 3359023) (lf 7969939303522319876164) (lf 3359023) (lf 3359023))) (node (node (lf 103914654638221) (lf 11677319212) (lf 103914654638221) (lf 103914654638221)) (node (lf 119310502125765) (lf 1004400584444756004) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 882782499758440460) (lf 68727060930605) (lf 68727060930605)) (lf 3309941)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 1004410481391730744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147497) (lf 8117540251321749930004) (lf 8121147497) (lf 8121147497)) (lf 117658683621420)))) (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 136353267253326) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241820741) (lf 945863686705791044) (lf 6241820741) (lf 6241820741)) (node (lf 16980599019) (lf 7453313358275015016484) (lf 16980599019) (lf 16980599019))) (node (node (lf 3020136461) (lf 1080983770423492698) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407757334) (lf 1135020364117213262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 990873288056143880) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 7453331383668640809016) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416376981) (lf 1080943082922999824) (lf 12416376981) (lf 12416376981)) (node (lf 1564859) (lf 860285394758287372) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 7748371178268217606156) (lf 860261) (lf 860261)) (node (lf 3522881) (lf 1062960569982451786) (lf 3522881) (lf 3522881))) (node (node (lf 1319055) (lf 109964048203820) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1004396186532397094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7453223277486374420500) (lf 16040943823) (lf 16040943823)) (lf 89619861700624))) (node (node (node (lf 2483134469) (lf 927848738104918074) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 136354475212896) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116066455) (lf 1062972120894373958) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 8117459195324550135844) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 13892722831) (lf 8264843985735028801552) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 1135043453861691476) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 846774590507466760) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 8707773031077955321912) (lf 3490065) (lf 3490065))) (node (node (lf 10537361555) (lf 1008892084880769052) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1004392886789505044) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 7453250294686092181516) (lf 7047274535) (lf 7047274535)) (lf 3490135)) (node (node (lf 4362346513) (lf 1117010363385823276) (lf 4362346513) (lf 4362346513)) (node (lf 892941) (lf 1062954526560845862) (lf 892941) (lf 892941)) (node (lf 16577880243) (lf 7305739396888977145876) (lf 16577880243) (lf 16577880243)) (lf 1116999919636250640))) (node (node (node (lf 4764803079) (lf 113263121031246) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 109964048367680) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711885015) (lf 1062968272133914712) (lf 16711885015) (lf 16711885015)) (node (lf 2105567) (lf 7969822193439333613606) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 122605478772744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 909834881834975240) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 8707773033276978577468) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 109961632448540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 972882532805312532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 8707691942095406694412) (lf 7181262891) (lf 7181262891)) (lf 3309923)) (node (node (lf 417827) (lf 9150593962542034059310) (lf 417827) (lf 417827)) (node (lf 925775) (lf 1004410480989077554) (lf 925775) (lf 925775)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575)) (lf 1116982328255512604))) (node (node (node (lf 5033271307) (lf 1080977173353726030) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357227327522) (lf 117661166649428) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733373595) (lf 945832893064773640) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 7969840210036866383914) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046450943836164) (lf 927851484065415184) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11658900734477227884572) (lf 122609640030216) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925349) (lf 6936642381429482881036) (lf 1925349) (lf 1925349)) (node (lf 3227955) (lf 8707836088069808390212) (lf 3227955) (lf 3227955))) (node (node (lf 121506572181645) (lf 12885426220) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746303684) (lf 882810541331480612) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091627) (lf 7969903243938975268876) (lf 139104396091627) (lf 139104396091627)) (lf 3539321)) (node (node (lf 10847144912192639614982) (lf 117660629778496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 1004418177973239864) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 1062930883168501780) (lf 66527500640313) (lf 66527500640313)) (lf 131952334995500))))) (node (node (node (node (node (lf 90117) (lf 1008913530592428078) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 13826064462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973385299) (lf 909832140706365500) (lf 5973385299) (lf 5973385299)) (node (lf 140754200477880) (lf 8707610890496253411364) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624254603) (lf 123156241842260) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 1117010368754810966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191345281055680184474) (lf 738671705165299720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 8117477213021594533930) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237015) (lf 1117002668415320080) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 12818645000) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 7969660049559096819724) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 8117477228414757322822) (lf 3506487) (lf 3506487))) (node (node (lf 8117414157133615939732) (lf 14630469676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7181295691) (lf 1004413778584485924) (lf 7181295691) (lf 7181295691)) (node (lf 138554573168874) (lf 945832894541742092) (lf 138554573168874) (lf 138554573168874)) (lf 3506557))) (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 16107044948) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151174) (lf 122608700686404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250171) (lf 7305757420083579682852) (lf 16846250171) (lf 16846250171))) (node (node (lf 79174300680324) (lf 1117015865977405536) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968320663) (lf 9298276019115222040654) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057749) (lf 882795691481792520) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195139) (lf 8707709980683172020280) (lf 3195139) (lf 3195139))) (node (node (lf 14564139157) (lf 8265123208911926280208) (lf 14564139157) (lf 14564139157)) (node (lf 11806492703664705601592) (lf 1004411577950584844) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 6272640659568023879692) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 8707854110164899299410) (lf 3342661) (lf 3342661))) (node (node (lf 1564827) (lf 13422460972) (lf 1564827) (lf 1564827)) (node (lf 6241738821) (lf 1004406082137194534) (lf 6241738821) (lf 6241738821)) (node (lf 8855513644349823500462) (lf 6936723450620822208532) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 109962102702096))) (node (node (node (lf 10000375941) (lf 109964250579008) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 109963377279030) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 111063493050442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 8707773020082839044132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13892968591) (lf 79170474704912) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 9150666047623862812768) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 909828284765110280) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326229) (lf 8707854095871248138296) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 13423050780) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1004403881905946644) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 12953329821) (lf 1117015860944044076) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 8121114709) (lf 828743702276407316) (lf 8121114709) (lf 8121114709)) (lf 878301993364799516))) (node (node (node (lf 13355901063) (lf 123158725681248) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 1080969471202066496) (lf 12953444497) (lf 12953444497)) (node (lf 1117015867454570696) (lf 129757338239080) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056383) (lf 8707745999584586399782) (lf 2056383) (lf 2056383))) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 105014769303560) (lf 1548349) (lf 1548349)) (node (lf 123709890961569) (lf 111057654333448) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309863) (lf 8707836083671761879100) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186389) (lf 1008892084881096732) (lf 103914386186389) (lf 103914386186389)) (node (lf 118210990497927) (lf 122605479460884) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 8117414146134136815628) (lf 16040943819) (lf 16040943819)) (lf 3342697)) (node (node (lf 1351717) (lf 12214501430) (lf 1351717) (lf 1351717)) (node (lf 925793) (lf 1004423675128807474) (lf 925793) (lf 925793)) (node (lf 16577880279) (lf 7748542319452104507412) (lf 16577880279) (lf 16577880279)) (lf 548908)))) (node (node (node (node (lf 155655) (lf 12886237248) (lf 155655) (lf 155655)) (node (lf 1515685) (lf 16644636792) (lf 1515685) (lf 1515685)) (node (lf 51132995624981) (lf 1004423675799896124) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 7748398213060121411620) (lf 2056315) (lf 2056315))) (node (node (lf 13624369291) (lf 138551552344148) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1117015866312949856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 828743699054886920) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 990885383489945642) (lf 17249050865) (lf 17249050865))) (node (node (lf 1499287) (lf 8265069165716397735952) (lf 1499287) (lf 1499287)) (node (lf 138551150198940) (lf 1004384090159480844) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 6125057699778824273932) (lf 1925315) (lf 1925315)) (node (lf 3277117) (lf 8117513259410799607882) (lf 3277117) (lf 3277117))) (node (node (lf 270363) (lf 16912449580) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1004421475165995044) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 8707836057283482812428) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 107214598209590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 131955757547606) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415315) (lf 1004413780866187334) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389500989) (lf 846766896878944292) (lf 8389500989) (lf 8389500989))) (node (node (lf 3154255887) (lf 1135039058432458864) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 1117012562409111636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1062939679260966920) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 8117450199120411656248) (lf 3293443) (lf 3293443))) (node (node (lf 118759605059732) (lf 9298167898639304491024) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559225) (lf 1004421473555382284) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 7748380185467472363532) (lf 15906676933) (lf 15906676933)) (lf 3342663)) (node (node (lf 1826967) (lf 138551887888428) (lf 1826967) (lf 1826967)) (node (lf 6241738765) (lf 1004411579695415334) (lf 6241738765) (lf 6241738765)) (node (lf 17248952557) (lf 6789167512429386874900) (lf 17248952557) (lf 17248952557)) (lf 107212048072720))) (node (node (node (lf 13221666949) (lf 981890282822516800) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 9298023806540972556346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 972892981051457618) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056879) (lf 8707836070477622345764) (lf 1056879) (lf 1056879))) (node (node (lf 1140957193) (lf 1134986279256424464) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558541550600218) (lf 122606687084582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 882808885621522440) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 8117450201319434911804) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 138548935098396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 109964384813188) (lf 1004410478975811604) (lf 109964384813188) (lf 109964384813188)) (node (lf 1621357445551800420) (lf 7231952416195958210572) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440993)) (node (node (lf 1843361) (lf 105564793733166) (lf 1843361) (lf 1843361)) (node (lf 131405532717199) (lf 972882534281707562) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407239156744292) (lf 7748479269057321205780) (lf 1675407239156744292) (lf 1675407239156744292)) (lf 107212853379100))) (node (node (node (lf 1188959098322862084) (lf 138551888470140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974417) (lf 9298167925027583557696) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357961290) (lf 765688905285599240) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1958111) (lf 6936804527508742930474) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 9150422809263519252496) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 107764957872136) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 1062964968028782600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375405) (lf 8117477227315245695044) (lf 3375405) (lf 3375405))) (node (node (lf 121508719730843) (lf 8265123215508996046876) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486430125394151096454) (lf 860280998322323492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 7453367388276404027404) (lf 15772246187) (lf 15772246187)) (lf 3482023)) (node (node (lf 1315106069256880132) (lf 13423296570) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1728595) (lf 1062972119552196658) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 8117513229723985657876) (lf 16577650871) (lf 16577650871)) (lf 105564055535660)))) (node (node (node (node (lf 1204357) (lf 14631329882) (lf 1204357) (lf 1204357)) (node (lf 58827026571307) (lf 119860592590926) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241853525) (lf 1004411581708681284) (lf 6241853525) (lf 6241853525)) (node (lf 8255266875) (lf 8707628904894762926116) (lf 8255266875) (lf 8255266875))) (node (node (lf 24740957921293) (lf 1008926174237950042) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 981897974504915022) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 909808493555515400) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018081) (lf 846774593460338738) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 963849490866536464) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1004393985764278284) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7231862344203410636812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 8707836091368343273546) (lf 3440961) (lf 3440961))) (node (node (lf 86441664369572614215221262) (lf 109963645501484) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 1062954526426628132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 6789140490831622602772) (lf 16175194347) (lf 16175194347)) (lf 102265520676922))) (node (node (node (lf 2483101701) (lf 109963646361658) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 136354072559706) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804250415255) (lf 1004423676470984774) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067180221) (lf 8117450188125295378468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9731956875) (lf 7084252365015470014480) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 1135030259721961556) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 909820588183601160) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 7969885253729721565240) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 10469343260) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 1062954524816015372) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (lf 3342675)) (node (node (lf 2214830097) (lf 119852807913516) (lf 2214830097) (lf 2214830097)) (node (lf 565261) (lf 1004421475300212774) (lf 565261) (lf 565261)) (node (lf 942131) (lf 8707664924895688933396) (lf 942131) (lf 942131)) (lf 1008913528579162128))) (node (node (node (lf 1006706695) (lf 1080971125838446656) (lf 1006706695) (lf 1006706695)) (node (lf 11745419407) (lf 9298167921729048674362) (lf 11745419407) (lf 11745419407)) (node (lf 136904298930391) (lf 122609640210514) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105595) (lf 6936741474914936373286) (lf 2105595) (lf 2105595))) (node (node (lf 87970662170764) (lf 100065222246416) (lf 87970662170764) (lf 87970662170764)) (node (lf 103916399583387) (lf 81368088477704) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 972880879511109640) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 7748542341442337062972) (lf 3195173) (lf 3195173))) (node (node (lf 51131384569877) (lf 864776895999770652) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004413777510744084) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7969822179145682452492) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 303139) (lf 138550143057966) (lf 303139) (lf 303139)) (node (lf 1071978770998018190) (lf 1062972119015325738) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 8707709960891962720276) (lf 8121147495) (lf 8121147495)) (lf 1008913529384468508))) (node (node (node (lf 145136608681988) (lf 1008919577168183374) (lf 145136608681988) (lf 145136608681988)) (node (lf 32439284424723) (lf 1008919579651211342) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 882782497342062600) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 7305757423382114566186) (lf 2105473) (lf 2105473))) (node (node (lf 10182981046450943836164) (lf 8265006115321614434320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311917) (lf 111063492804616) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 129749620686856) (lf 942183) (lf 942183)) (node (lf 3408175) (lf 8117513256112264724548) (lf 3408175) (lf 3408175))) (node (node (lf 121506840682637) (lf 109962840096812) (lf 121506840682637) (lf 121506840682637)) (node (lf 118760746303684) (lf 860288694903832612) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584194605) (lf 8707745985290935238668) (lf 7584194605) (lf 7584194605)) (lf 3342709)) (node (node (lf 30239724199943) (lf 138550948364346) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 891817741928415288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121032793) (lf 972858890352525332) (lf 8121032793) (lf 8121032793)) (lf 119857706909740)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 138552290541646) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 1004418178778546244) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599003) (lf 7969822192339821985828) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321394720907) (lf 1135026963804553306) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107957927) (lf 9150593980134220103758) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 81370839941128) (lf 8389369947) (lf 8389369947)) (node (lf 17248821441) (lf 7748479288848530505784) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563860629) (lf 1116971880478834704) (lf 14563860629) (lf 14563860629)) (node (lf 1564855) (lf 1004403881369075724) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 7969732107153134878732) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8117540285406610391122) (lf 3547567) (lf 3547567))) (node (node (lf 1564833) (lf 927847081589604396) (lf 1564833) (lf 1564833)) (node (lf 614469) (lf 860285396503117862) (lf 614469) (lf 614469)) (node (lf 16040943791) (lf 7748371182666264117268) (lf 16040943791) (lf 16040943791)) (lf 10939924496))) (node (node (node (lf 4630618117) (lf 981886984287633466) (lf 4630618117) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 138553498501216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061571270) (lf 1004418179181199434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224522429) (lf 8707755005684329529380) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745222795) (lf 9297861653864642740240) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 9298167939321234718810) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 909824986230177800) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178773) (lf 7969939296925250109496) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 1080949679992438812) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 860278798225293332) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7748398199865981878284) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 6509830161) (lf 1008926169741606956) (lf 6509830161) (lf 6509830161)) (node (lf 7315628101) (lf 1062972118746890278) (lf 7315628101) (lf 7315628101)) (node (lf 16846315731) (lf 7453313349478921994260) (lf 16846315731) (lf 16846315731)) (lf 89620667007004))) (node (node (node (lf 4765048839) (lf 13423108180) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1008916280579457088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930377) (lf 1062972122102333528) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105535) (lf 7231970444888118886438) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 9664364560) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 105014366601224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 945863679390810120) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 8117513251714218213436) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 981894680399265820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 1004421474092253204) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040960235) (lf 7231970430594467725324) (lf 16040960235) (lf 16040960235)) (lf 3342691)) (node (node (lf 1351843) (lf 9150666020136072118318) (lf 1351843) (lf 1351843)) (node (lf 647185) (lf 891817741525762098) (lf 647185) (lf 647185)) (node (lf 16712130803) (lf 8117450179329202356244) (lf 16712130803) (lf 16712130803)) (lf 1134996726765027356))) (node (node (node (lf 5033517067) (lf 1117005970372755534) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 123158724870228) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003407855819) (lf 972854491231649800) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 8117414162626811232298) (lf 8658067521) (lf 8658067521))) (node (node (lf 1243039678521843716) (lf 109960827142160) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 11658900736126696652828) (lf 118760074313736) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990885) (lf 7231790286609372577804) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 990899677141106756) (lf 3277107) (lf 3277107))) (node (node (lf 121508719730837) (lf 1638444) (lf 121508719730837) (lf 121508719730837)) (node (lf 14497161414) (lf 1004410480049553444) (lf 14497161414) (lf 14497161414)) (node (lf 139104396091621) (lf 8117477196528920117260) (lf 139104396091621) (lf 139104396091621)) (lf 3187075)) (node (node (lf 12282355879) (lf 119859653066816) (lf 12282355879) (lf 12282355879)) (node (lf 1089988771729391762) (lf 1004423675531460664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445145505848) (lf 6272640672762163413028) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136350381572140))))) (node (node (node (node (node (lf 155653) (lf 1080971124630487086) (lf 155653) (lf 155653)) (node (lf 1368229) (lf 1638484) (lf 1368229) (lf 1368229)) (node (lf 48933972369429) (lf 945860937725395004) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708208312) (lf 6789167521225479897124) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11476787339) (lf 123158389325908) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 1080983770759037018) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675162) (lf 747678904554258440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 909820590197129258) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 1135017066924834832) (lf 5838921751) (lf 5838921751)) (node (lf 105565801365660) (lf 129755190755336) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892547) (lf 8117234002149041668108) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 8707809067571555745862) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 15033172012) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6107521035) (lf 945860936114782244) (lf 6107521035) (lf 6107521035)) (node (lf 138554371817700) (lf 8707809035685718540300) (lf 138554371817700) (lf 138554371817700)) (lf 3539325))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 16643981396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 1062957277017636932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 7453331372673524531236) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771571798154) (lf 1135030264486920288) (lf 85771571798154) (lf 85771571798154)) (node (lf 7010591510958326464662) (lf 1135024762163740756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 909817289648668680) (lf 53332555767837) (lf 53332555767837)) (node (lf 3219847) (lf 7453367412465659838520) (lf 3219847) (lf 3219847))) (node (node (lf 14564139169) (lf 9150566924451595370512) (lf 14564139169) (lf 14564139169)) (node (lf 96718788228421268288241696) (lf 909832137485139980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 827461) (lf 6789149493632830849036) (lf 827461) (lf 827461)) (node (lf 3162439) (lf 1062964968028962898) (lf 3162439) (lf 3162439))) (node (node (lf 1826971) (lf 123158724870188) (lf 1826971) (lf 1826971)) (node (lf 7315480645) (lf 882810541465698342) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 7231871355800711905300) (lf 1974385) (lf 1974385)) (lf 109964250185744))) (node (node (node (lf 11074117765) (lf 927847087293972544) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 9298276005921082507318) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 122609103339594) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 8117513238520078680100) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7600842263877932630150) (lf 1008885487811002384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 9298240000213807661152) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944732) (lf 972878680487821320) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391773) (lf 7453367414664683094076) (lf 3391773) (lf 3391773))) (node (node (lf 12550627467) (lf 10469670940) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 860290892853379092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 6936777489418304241676) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 15100813469) (lf 1135030259721961516) (lf 15100813469) (lf 15100813469)) (node (lf 5302214727) (lf 1004410480452206634) (lf 5302214727) (lf 5302214727)) (node (lf 8389550165) (lf 8707691946493453205524) (lf 8389550165) (lf 8389550165)) (lf 837759151358033948))) (node (node (node (lf 13356032135) (lf 131954818441328) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 1135012667535818816) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 666609712007053320) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 7969903258232626429990) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 8264961079325340647440) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 105015306240008) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564942040) (lf 1062960569982205960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 8707854098070271393852) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 1080949679992766492) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1062972117538930708) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 846753702739410956) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 1315075282931302404) (lf 123157516910646) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 794641) (lf 105015306682418) (lf 794641) (lf 794641)) (node (lf 16577880247) (lf 909808495569223700) (lf 16577880247) (lf 16577880247)) (lf 1597484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1638595) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12349391012) (lf 16913072252) (lf 12349391012) (lf 12349391012)) (node (lf 5704933445) (lf 1062954528037240892) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 7969759141945038684196) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624500363) (lf 1008923977362178134) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1135030264822464608) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 846758097832804360) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050849) (lf 8707854088174666743850) (lf 17249050849) (lf 17249050849))) (node (node (lf 1761431) (lf 8855364976076177129488) (lf 1761431) (lf 1761431)) (node (lf 138551351550108) (lf 860277698176778252) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925283) (lf 6272631652368769122316) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 945866979402203210) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 864791188308672556) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 990896932388569124) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 990868890815528972) (lf 7584210991) (lf 7584210991)) (lf 3506559))) (node (node (node (lf 1089541) (lf 981884785264377910) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 136353804124246) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748119) (lf 1004418178912763974) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389369917) (lf 8707709969688055742500) (lf 8389369917) (lf 8389369917))) (node (node (lf 3154239499) (lf 702640709660016656) (lf 3154239499) (lf 3154239499)) (node (lf 9076653868811560468630) (lf 1135026961187029076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 846767993437601800) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 882806689014251576) (lf 3318163) (lf 3318163))) (node (node (lf 118759605141654) (lf 9150666003643397701648) (lf 118759605141654) (lf 118759605141654)) (node (lf 141300197728441) (lf 1004423672578670604) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 7969741114352389636108) (lf 15906676901) (lf 15906676901)) (lf 3162443)) (node (node (lf 1564815) (lf 1008919572671741996) (lf 1564815) (lf 1564815)) (node (lf 7315480589) (lf 1004413778718703654) (lf 7315480589) (lf 7315480589)) (node (lf 140753663541484) (lf 6936741465019331723284) (lf 140753663541484) (lf 140753663541484)) (lf 981874338628845584))) (node (node (node (lf 13221798021) (lf 1008911880586788928) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 1135017069743407162) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1004421478253002834) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007735) (lf 990882084955062308) (lf 1007735) (lf 1007735))) (node (node (lf 10035172900632860393480) (lf 7600842263873569800208) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648939) (lf 122608834625599) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 891816085010481160) (lf 778331) (lf 778331)) (node (lf 3440927) (lf 882808888037507132) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 900822190524940316) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 891817739512496148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361843598311524) (lf 7305739392490930634764) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490145)) (node (node (lf 15100813457) (lf 13423198254) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 990896932791222314) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675405039730720852) (lf 7969840197942238478356) (lf 1675405039730720852) (lf 1675405039730720852)) (lf 963877533110681628))) (node (node (node (lf 1188959098322862084) (lf 113262784577614) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16174817425) (lf 9150666030031676768320) (lf 16174817425) (lf 16174817425)) (node (lf 104576584825608357357961242) (lf 801717702841434120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958079) (lf 7969822195638356869162) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 9297996761853464100880) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860077) (lf 122608700391432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564909216) (lf 1062968266563715080) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391789) (lf 909834883848290372) (lf 3391789) (lf 3391789))) (node (node (lf 88521223348365) (lf 9298140883638609985564) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466154191170060422) (lf 1004396186398179364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 7748515293456293724172) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 10773348923200854310916) (lf 12482936890) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033618231379) (lf 1004406083345154104) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 945837292588253204) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939433004)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 123159127523406) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973385285) (lf 909834889686761540) (lf 5973385285) (lf 5973385285)) (node (lf 8255135803) (lf 6936777502612443775012) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946296333) (lf 1008926176385433690) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 1080977167783460942) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869909) (lf 945837291111350280) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 8707709977384637136946) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429642887) (lf 981863889644453904) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 860280996711710732) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 7305649320498383061004) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 990902975675990090) (lf 3473729) (lf 3473729))) (node (node (lf 1319067) (lf 927843783054671916) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 1062972118612672548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 6936714443421567451156) (lf 16175194343) (lf 16175194343)) (lf 734172510832263184))) (node (node (node (lf 4630585349) (lf 109964250529850) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 138553095848026) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804116164807) (lf 108864469794886) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067049149) (lf 882795693897973796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9731956871) (lf 900805697044971536) (lf 9731956871) (lf 9731956871)) (node (lf 12953526455) (lf 1117024657037197396) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 990885382684229640) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293449) (lf 7969903268128231079992) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 109961632120860) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 1062972117002059788) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 6936741460621285212172) (lf 7449944167) (lf 7449944167)) (lf 3408215)) (node (node (lf 4362346525) (lf 131948912214060) (lf 4362346525) (lf 4362346525)) (node (lf 893021) (lf 1004423674323501094) (lf 893021) (lf 893021)) (node (lf 7718199347) (lf 6936804515414115024916) (lf 7718199347) (lf 7718199347)) (lf 1080953530431176720))) (node (node (node (lf 1543577607) (lf 1135012670153392192) (lf 1543577607) (lf 1543577607)) (node (lf 16040452239) (lf 9150666026733141884986) (lf 16040452239) (lf 16040452239)) (node (lf 15101272279) (lf 1062972121699680338) (lf 15101272279) (lf 15101272279)) (node (lf 2105591) (lf 8707628905994274553894) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 105562780467216) (lf 1204243) (lf 1204243)) (node (lf 138001260109979) (lf 105013292728328) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 990895278289027080) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 8117477222917199183932) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687948871) (lf 945860935041040404) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 8117396131735627300876) (lf 7315742795) (lf 7315742795)) (lf 3195235)) (node (node (lf 319523) (lf 8265069182209072152622) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 860290894866645042) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 7453367392674450538516) (lf 8121147479) (lf 8121147479)) (lf 1080953531236483100))) (node (node (node (lf 1138699) (lf 1008919579315667022) (lf 1138699) (lf 1138699)) (node (lf 63225878470707) (lf 1080977173689270350) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 891789696731021320) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067577) (lf 7453331375972059414570) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243039678521843730) (lf 9150449830861283524624) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 68723839311901) (lf 122609103093768) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 945863680867319876) (lf 3506479) (lf 3506479))) (node (node (lf 121508719763613) (lf 12214255660) (lf 121508719763613) (lf 121508719763613)) (node (lf 118760746303684) (lf 1004403882979688484) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389500973) (lf 891789699013197836) (lf 8389500973) (lf 8389500973)) (lf 3252619)) (node (node (lf 56628540203047) (lf 13423345728) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 1004411580903374904) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121032761) (lf 990873288862040084) (lf 8121032761) (lf 8121032761)) (lf 123156241842220)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 14362001492) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820693) (lf 1004421477313478724) (lf 6241820693) (lf 6241820693)) (node (lf 16980598971) (lf 8117396144929766834212) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321394720901) (lf 1135026965952036954) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669463) (lf 9298167932724164952142) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 1062930883167813640) (lf 6241869853) (lf 6241869853)) (node (lf 9482761497348356702400) (lf 7969840217733447778360) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14564139159) (lf 1134986279256752144) (lf 14564139159) (lf 14564139159)) (node (lf 1564847) (lf 860290892316508172) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 8117306059743079727116) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 972892975212986450) (lf 3178821) (lf 3178821))) (node (node (lf 1826977) (lf 105558753935404) (lf 1826977) (lf 1826977)) (node (lf 761931) (lf 1004400584578973734) (lf 761931) (lf 761931)) (node (lf 16040911055) (lf 8117306064141126238228) (lf 16040911055) (lf 16040911055)) (lf 837759150552727568))) (node (node (node (lf 2483200005) (lf 1008908582051905594) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 136355548954736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8191327264458147414166) (lf 972888583004946506) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 7748542328248197529636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13892706443) (lf 9664036880) (lf 13892706443) (lf 13892706443)) (node (lf 1581241) (lf 9150666044325327929434) (lf 1581241) (lf 1581241)) (node (lf 138553499295962) (lf 1062947375842476040) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195157) (lf 8117540271112959230008) (lf 3195157) (lf 3195157))) (node (node (lf 12550643867) (lf 100066027552796) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 860280997248581652) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7969759128750899150860) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 6510092321) (lf 1117012562409111596) (lf 6510092321) (lf 6510092321)) (node (lf 6241689613) (lf 860285396771553322) (lf 6241689613) (lf 6241689613)) (node (lf 16846315699) (lf 7748461254658811691028) (lf 16846315699) (lf 16846315699)) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 13423370324) (lf 11208351879) (lf 11208351879)) (node (lf 1581231) (lf 1080973874617516096) (lf 1581231) (lf 1581231)) (node (lf 15101272265) (lf 122610311299164) (lf 15101272265) (lf 15101272265)) (node (lf 2056439) (lf 8707709970787567370278) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 122606552645640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321753) (lf 1062957271447273480) (lf 6510321753) (lf 6510321753)) (node (lf 3162407) (lf 8707809062073997606972) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663780156267462668) (lf 1080973872201596956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486189767) (lf 990896931314827284) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846266603) (lf 7305757406889440149516) (lf 16846266603) (lf 16846266603)) (lf 3178857)) (node (node (lf 1368227) (lf 102266795671606) (lf 1368227) (lf 1368227)) (node (lf 7584096335) (lf 1004411580500721714) (lf 7584096335) (lf 7584096335)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791)) (lf 1135014318951071772))) (node (node (node (lf 9597722763) (lf 1135020368882270286) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 131954818023508) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855771) (lf 990868890009567240) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 846770195413827626) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312403) (lf 981894679593959440) (lf 10537312403) (lf 10537312403)) (node (lf 106115557187741) (lf 122610042732552) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 7305577262904345001996) (lf 1876163) (lf 1876163)) (node (lf 3326259) (lf 8707854102468317904964) (lf 3326259) (lf 3326259))) (node (node (lf 121508719730829) (lf 13825065004) (lf 121508719730829) (lf 121508719730829)) (node (lf 14497161412) (lf 891817740586237988) (lf 14497161412) (lf 14497161412)) (node (lf 1135039063399416036) (lf 909804097522712588) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3219847)) (node (node (lf 11745419399) (lf 123158187999296) (lf 11745419399) (lf 11745419399)) (node (lf 1089990970752647314) (lf 1062972119954849848) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775325369) (lf 6936723459416915230756) (lf 136905775325369) (lf 136905775325369)) (lf 11678277678))))) (node (node (node (node (node (lf 286725) (lf 12215148598) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 15034024032) (lf 12416508069) (lf 12416508069)) (node (lf 51132995625029) (lf 972882535489667132) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315055288) (lf 6936741473815424745508) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13624270987) (lf 131954482479188) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1135026966287581274) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029609626) (lf 765693303332175880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 8707809052178392956970) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237139) (lf 927820693713305616) (lf 1237139) (lf 1237139)) (node (lf 138551351550138) (lf 129757338238984) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 666609717644263436) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 8707854103567829532742) (lf 3391803) (lf 3391803))) (node (node (lf 8117414155484147122316) (lf 16107044908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979639883) (lf 1004418176631062564) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554573168868) (lf 8117540246923703418892) (lf 138554573168868) (lf 138554573168868)) (lf 3359103))) (node (node (node (lf 1335443) (lf 864791194952532022) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 16912449620) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215052822) (lf 1062972120760156228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 7969840206738331500580) (lf 2072701) (lf 2072701))) (node (node (lf 85771370446980) (lf 1117024659922944112) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651925158) (lf 1008926169741606996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 972867685371379720) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 7748515317645549535288) (lf 3252619) (lf 3252619))) (node (node (lf 101165808402580) (lf 9298140877041540218896) (lf 101165808402580) (lf 101165808402580)) (node (lf 11806492703664705601568) (lf 1004413776973873164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 827429) (lf 6936723446222775697420) (lf 827429) (lf 827429)) (node (lf 3211591) (lf 1062970465587101788) (lf 3211591) (lf 3211591))) (node (node (lf 1237135) (lf 131954818023468) (lf 1237135) (lf 1237135)) (node (lf 5033730061) (lf 1004410480183771174) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 7453232284685629177876) (lf 7584194665) (lf 7584194665)) (lf 927831143100301328))) (node (node (node (lf 13221601413) (lf 927848738507571264) (lf 13221601413) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 900825491073138746) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53332287348821) (lf 1062960575552520266) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548160517701820) (lf 8707809048879858073636) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1187857) (lf 1080943082922672144) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 9298276029010826690656) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553499295900) (lf 990893079265738760) (lf 138553499295900) (lf 138553499295900)) (node (lf 3490077) (lf 7748515319844572790844) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 123155772080156) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 1004406080929234964) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720617126) (lf 801717706465624076) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375457)) (node (node (lf 1319057) (lf 1117024657037197356) (lf 1319057) (lf 1319057)) (node (lf 7449731143) (lf 1004411579963850794) (lf 7449731143) (lf 7449731143)) (node (lf 8389599317) (lf 7231970434992514236436) (lf 8389599317) (lf 8389599317)) (lf 864780749122306076))) (node (node (node (lf 891803995751956615) (lf 131954818703472) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1581201) (lf 8855446067257749012544) (lf 1581201) (lf 1581201)) (node (lf 51133398278219) (lf 738667307118723080) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 8707836071577133973542) (lf 2023647) (lf 2023647))) (node (node (lf 14161207443) (lf 7084387473004291375120) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 105015708942344) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 972892974139195400) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162411) (lf 1062952873401057340) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186381) (lf 1116978477548601372) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489772093634) (lf 860278799299035172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 8707709956493916209164) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 1315106069726666786) (lf 138550679928886) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 925713) (lf 122607492726834) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 8707773011286746021908) (lf 16577781975) (lf 16577781975)) (lf 100066497314860)))) (node (node (node (node (lf 1106053) (lf 1597524) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 13825114190) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 1062972120223285308) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 8117333094534983532580) (lf 8389615675) (lf 8389615675))) (node (node (lf 7453250302387237781643) (lf 1080981571400237142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 1117024662405972080) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 882786895388639240) (lf 6510321755) (lf 6510321755)) (node (lf 17249050817) (lf 1062942977796407338) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282159251) (lf 9150512881256066826256) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1004392886252634124) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 6789140486433576091660) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 8707809069770579001418) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 109963377033260) (lf 270351) (lf 270351)) (node (lf 129206509461643) (lf 1004423674189283364) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449927727) (lf 8707854071681992327180) (lf 7449927727) (lf 7449927727)) (lf 89620667195420))) (node (node (node (lf 872488965) (lf 1008913531129298998) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 123159932829786) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415303) (lf 972886383981690950) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 7453367401470543560740) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154239495) (lf 85771570872336) (lf 3154239495) (lf 3154239495)) (node (lf 1515577) (lf 1080987063388209236) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 1062940778772611080) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 8707746009480191049784) (lf 3350935) (lf 3350935))) (node (node (lf 118759605141652) (lf 9298239956233342550032) (lf 118759605141652) (lf 118759605141652)) (node (lf 17248559289) (lf 105012756545548) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 8707610877302113878028) (lf 15369543845) (lf 15369543845)) (lf 3162451)) (node (node (lf 1826959) (lf 1080977167783411756) (lf 1826959) (lf 1826959)) (node (lf 761925) (lf 1004418176765280294) (lf 761925) (lf 761925)) (node (lf 1990771) (lf 8117333085738890510356) (lf 1990771) (lf 1990771)) (lf 981891930814890000))) (node (node (node (lf 882795696851353733) (lf 1008913531800387648) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11745452175) (lf 981886979388637242) (lf 11745452175) (lf 11745452175)) (node (lf 1549291054346977364) (lf 1004423677276291154) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1007727) (lf 8707854084876131860516) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 8264925050528321617936) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 105012755791880) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 909830483788398600) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 8707746011679214305340) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 8264979100320919928860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 1004411578487455764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361844068098150) (lf 7453313345080875483148) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3514795)) (node (node (lf 15101075617) (lf 119858445107246) (lf 15101075617) (lf 15101075617)) (node (lf 999912930287337614) (lf 1004423674591936554) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407238753976404) (lf 8117414150532183326740) (lf 1675407238753976404) (lf 1675407238753976404)) (lf 981874339434151964))) (node (node (node (lf 145136138895364) (lf 963883583041880142) (lf 145136138895364) (lf 145136138895364)) (node (lf 131954281660560) (lf 9298276011418640646208) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357895706) (lf 828739301008310280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1827007) (lf 8707691958588081111082) (lf 1827007) (lf 1827007))) (node (node (lf 1220629) (lf 900825488254566416) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 108864469516296) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 120953259130888) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 8707773037675025088580) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682645) (lf 9298167905236374257692) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 860285396368900132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 8117450174931155845132) (lf 8389533805) (lf 8389533805)) (lf 3277173)) (node (node (lf 125355399856260) (lf 123157785346106) (lf 125355399856260) (lf 125355399856260)) (node (lf 102158438020456222141603906) (lf 882810542673657912) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2039929) (lf 8707809040083765051412) (lf 2039929) (lf 2039929)) (lf 13086916652)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 131955220676686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973385237) (lf 1004413780731969604) (lf 5973385237) (lf 5973385237)) (node (lf 16980599027) (lf 6936804524210208047140) (lf 16980599027) (lf 16980599027))) (node (node (lf 3020038157) (lf 1080983768276009050) (lf 3020038157) (lf 3020038157)) (node (lf 93696104730989123407855638) (lf 1117005965339295822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 972858889278226440) (lf 68725718605909) (lf 68725718605909)) (node (lf 17248952545) (lf 7231970454783723536440) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 1008885487811330064) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 765688908842614796) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 7453223273088327909388) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8707854105766852788298) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 1008908577555300396) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 860280998456541222) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 7231862348601457147924) (lf 16175194319) (lf 16175194319)) (lf 878287698908119056))) (node (node (node (lf 1409392645) (lf 927843788759089210) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 131956428636256) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 1062958376529264710) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 8707745998485074772004) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745239183) (lf 702640712344371216) (lf 11745239183) (lf 11745239183)) (node (lf 1515703) (lf 1135039055815114836) (lf 1515703) (lf 1515703)) (node (lf 123709890977949) (lf 1062942977795899400) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326217) (lf 8117477220718175928376) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 85767544471580) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 860277698713649172) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7231889365801174908940) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 6509830173) (lf 138546787287084) (lf 6509830173) (lf 6509830173)) (node (lf 761869) (lf 105014501376038) (lf 761869) (lf 761869)) (node (lf 16577880275) (lf 7231952420594004721684) (lf 16577880275) (lf 16577880275)) (lf 1080971122617221136))) (node (node (node (lf 2617319431) (lf 113263120769102) (lf 2617319431) (lf 2617319431)) (node (lf 96218744414351) (lf 927851487286640704) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564384969) (lf 990910678095855704) (lf 14564384969) (lf 14564384969)) (node (lf 2105583) (lf 7231952430489609371686) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 13422952464) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 81370235961352) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 1062952873400696840) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 909830485801779260) (lf 3260709) (lf 3260709))) (node (node (lf 85835946946058649289785356) (lf 927851484870721564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 1004418175557320724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 828739304229896204) (lf 7315742763) (lf 7315742763)) (lf 3260771)) (node (node (lf 352291) (lf 981880382318870574) (lf 352291) (lf 352291)) (node (lf 794703) (lf 882810542271004722) (lf 794703) (lf 794703)) (node (lf 8121147447) (lf 7748515297854340235284) (lf 8121147447) (lf 8121147447)) (lf 1080971123422527516))) (node (node (node (lf 2885787659) (lf 1080977171206242382) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 1117005970708299854) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 909804095508938760) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067569) (lf 7748479281151949111338) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243039678052057092) (lf 9298023783451228373008) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723570745373) (lf 115461539381256) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 6789068428839538032652) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 8707809066472044118084) (lf 3162419) (lf 3162419))) (node (node (lf 103914386137229) (lf 12482723884) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490503876) (lf 860290893927120932) (lf 13490503876) (lf 13490503876)) (node (lf 110016824881924623630630956) (lf 7748542315054057996300) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3449251)) (node (node (lf 10847144907794593103878) (lf 12885590080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 1004413779926663224) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8120901689) (lf 8707854076080038838292) (lf 8120901689) (lf 8120901689)) (lf 123158389325868)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 14630469716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5704818709) (lf 1004423676336767044) (lf 5704818709) (lf 5704818709)) (node (lf 16846315707) (lf 8707691955289546227748) (lf 16846315707) (lf 16846315707))) (node (node (lf 702640716170477700) (lf 1080987066810892384) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 9150666037728258162766) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 765702099425329160) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 8117414170323392626744) (lf 3162371) (lf 3162371))) (node (node (lf 12416458901) (lf 8265105194513416765456) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 882810539720867852) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 738667311682322444) (lf 893029) (lf 893029)) (node (lf 3195205) (lf 8707836095766389784658) (lf 3195205) (lf 3195205))) (node (node (lf 1269911) (lf 963875879145439276) (lf 1269911) (lf 1269911)) (node (lf 893003) (lf 1004403883113906214) (lf 893003) (lf 893003)) (node (lf 16040911023) (lf 738671709728833556) (lf 16040911023) (lf 16040911023)) (lf 864780748316999696))) (node (node (node (lf 4630683653) (lf 1008913531397734458) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 138554572243056) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9076798002144061571222) (lf 1004421477716131914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910172) (lf 8117477209723059650596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 11745222791) (lf 109960826814480) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 9298239996915272777818) (lf 16711688377) (lf 16711688377)) (node (lf 123160135155868) (lf 846777889042399240) (lf 123160135155868) (lf 123160135155868)) (node (lf 3277077) (lf 972878681561825336) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 102265050841116) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 860285395295158292) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8117333081340843999244) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 1319069) (lf 1135026961187029036) (lf 1319069) (lf 1319069)) (node (lf 7315431437) (lf 1004403883382341674) (lf 7315431437) (lf 7315431437)) (node (lf 16309182643) (lf 7969822183543728963604) (lf 16309182643) (lf 16309182643)) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 117661167542358) (lf 13355835527) (lf 13355835527)) (node (lf 1433745) (lf 1135017070146060352) (lf 1433745) (lf 1433745)) (node (lf 16711950553) (lf 1062972122370768988) (lf 16711950553) (lf 16711950553)) (node (lf 2056431) (lf 7748515307749944885286) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 105014500835336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 1062958370958917640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211559) (lf 8117540273311982485564) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736230924) (lf 1135017067730141212) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 1004423673115541524) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726091) (lf 7453331359479384997900) (lf 15906726091) (lf 15906726091)) (lf 3211625)) (node (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 6510206993) (lf 945860937054306354) (lf 6510206993) (lf 6510206993)) (node (lf 16712130775) (lf 7453376399873705295892) (lf 16712130775) (lf 16712130775)) (lf 107214061027372))) (node (node (node (lf 10403029131) (lf 117660831105108) (lf 10403029131) (lf 10403029131)) (node (lf 133603213631667) (lf 136352864600148) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 76972793364488) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034785) (lf 8707709972986590625834) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537312389) (lf 1008916277358231568) (lf 10537312389) (lf 10537312389)) (node (lf 139101174472891) (lf 120959097602056) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 7453151215494289850380) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 1062957271447568452) (lf 3359031) (lf 3359031))) (node (node (lf 6936696433977169445004) (lf 688172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663051) (lf 1004411579561197604) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 8707773006888699510796) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391869)) (node (node (lf 12282290311) (lf 136352327729216) (lf 12282290311) (lf 12282290311)) (node (lf 8929206034056095482002) (lf 882810542942093372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956054201) (lf 7453232293481722200100) (lf 141303956054201) (lf 141303956054201)) (lf 927848737299611694))))))
set_option maxRecDepth 524288 in
private def p25181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc01f80f71f560d121fdc5bf01da0fea7efc4cb0d0e137c75d832685bb0c6416e4fdd832a067c0934fdb833a06ac0934fd9809a0d427ebc1bf033e060a7eac0e307f93f4e26a84d707ed14fe2a1853f0ce109ee0ec827a937b06fc09349b993720fb44de4fd18682038c1fd4fcf8c3a0b72347c68f06613f361a083fa9f9714dc02c8fc98a9a3f1e0378fc58ec21ad63a286b485bf0c6416f4fc38632187416f4fc1827a06127dfc56b011a088a7dec51b0a99167e2cf859b0a253eee0eb8077043113b634b84ec9f73146c1a24fb7876e0ecc1d08eea9f6b043421f4fb3832a067c0944fb183ae01ec10c41ef83b607ba390c7450e413ebe06c803d08223ddc7d6cf7101ed1b063a286c083df01140f74fab8e461b0e38686c29f5310742088ce89f4f113426f4fa5862e1a6c0e783309f471a6c27541ed8a3e00cc0f64fa18a46155c0eb80771f2a085c7a886d09f3f0cf426c84d706dd3e7634d8f9c8def1dec37b4f9d89a6073c2764f9b838e3e6605c80d2825f147c71b412b8256065c0974f8f81da0ffa14bc313052d01ae03586a50e3d3e1e04183929f0b04fc09d83928223135c088802b027206c2378c7890de13e060cd81ad01a53df63a486c58f021b1230cc10d025902a630c86170a250296052801101513dce041839487a3136406183d09ec3020c1cb4ebb8e2e1d363a7874c9d23010c06e802a8efb042c0e482b50259164e18c86230b2619c23b3c4d506321894338434d80960d320c4c5bf01da0a1a0c3c187032a0622373c41f01ae03e20f5c51d03d51ace0f486ad80da1a9e36986a58efa1aca0f6c1d3046a07b2350c04302ee040221bcebf1d2210dc106453180b201ba21bccc51d22386c3528515086e14ac76086ad03d21b5435387670da21a8437385311d6a15540e98f611cda01ec10c82c31ee6189c314862b1d7a3a7475d804702fa131c0548309039a1a6c7b44f738aaa169c2bb4f61998a1a9421b852b1d8214c475a84ff09f23d8c75dc3ad1aa536fe0a684650e4b189c26246ad89fe13e41158f7d1ec239b221bccc51d22386c0e986a50a2a07ac7b98cc51d521a942988eb5066e145436c86ad0e420d141d383a3083e10343928d531d7a36fc75d804302f210dc09681c701513dce27e84f71ee61c966628e911c361a9428a8f7f0d421c927bfc1d30da207aa392ccc51d66016435285311d6a0cdc39283c51e993dce032837d06d93a46662852f1d521a942988eb50a5a0e9476046098c3a19c2302c6090caa1812352c03500663e3c75445318a6213f427c86a506660ce47548ebb0a563b041cb8471076a3af2357c68b0c7d1a9628a8e911d5214bc2958e1b1d820ee46a980470ebe1b6c35787330d491d7e0e981ea8d4b169c27e84f90a620e5c232851509fe1b4c352875f0a9613cc29b85391d663964032802b01aa0ed475e84711d760fcc2088dbf02f2029a748ce91075e3af2748cf7f0a623314748871f0d4a1acc38e86a10e5e3e0423284711ee63aec6df85b107e6002c1d98d53008605e405080c700d93e0629884fd09f20e5a7bfc41f083210346df8ebd1d76038c7bf4e918a2a13f427c8345083210347c283968a63331428a80210106354c0178f9b1d520ccc29883451f0e3dfc75e4531998a020c6a9802f011a39b47c085150e421ab436c85311d8214b40f48e1a8a631c7435087530dce3e6c75483330106354c0468e6d1f02075c03a80210aae3e642988e909f37020c6a9852b07723b027ccc4ff09f6086416182889f0f0ef41d18f869eff13f427d840d1efd3e5e314841d0b9d3e560e98039046e07b27c9c1d3044e07b27c8c09f02c205b40d847758eea1d9a7c7c52f1c353e3631585ce9f17169c2a54f89838e04b27c3ceb50106354a7c2cebd08e23aea354c6a90ede173a298c56d03b214542d9853109ea14e41028e589f0717ac08b82a89f0308c41148ec10a5a386a7bfcebb08e20ff27bec22b046e39b40408d529ef7143c27d83509ef3104406c80f89eef149c0f64f758bd6045c21f4f7388ca11c475d83390b6203641f94f718dae1afe3b486be9edf011c1a64f6d8c3612127b5c081013d3da626984ec9ecb0cfc7b24f67823e04640d84f658ad602341ca4f6381023d86126822081bb037c06e81b09ea710e42f640078a72001c2a686dd9ea61b721e8c5a107a13d7e26c85a107a919261178e0e86970cec1a546478c8e194c3244f5d89b20f427adcf4503611b9635786e48e531d14394472d8ef61cb27acc33b06a13d5e3508724800f001c000853903ed3d563928f538ef61d727a8c77b0dcd3d3e08681b09e9b14dc1ab4f4b8d4a1d7a37dc6a90df51c9e3528726869f0cec1a746df8efa1b7a7a4c0e10201045608a8d1e8df31dec36e46e98df21dd43744f4783b607ba2c3c5390a99160e0718100822b14bc6b841118222045401541138b0e13e42c1410f8226043c0154f458212041c0154f438c3604fc2424327861e0c9a7a0c0e1050d244e48d89170896244a79fc197033e061279ec1bf021604b279dc13b027e0e5a79cc3bf1d893cde32d865902ca05bc0d84f35833206840c241e983a607a213fc1dd0a0609fc1014f3395120f944804f3187c60f645394f2f80ba01840d84f2d808e0d42795c04302013ca67948f2b005e00cc67a4f2b9e52320c01c8c649e5300c401b803d18cd) (q (ReplayFast.packedGroup 6 0x4ec015429f853e0a1a83dc2bd1f4941e609e8fc2a0ef178c33850758c3e0b74839c5b90ce141c62c88248a0df070c7e0506d80923d1a835c54d20d33d2c36950678b661d4a832c62305bd418e30d84b50c89415609982e702b540b617a902ca0971a5c27550478ac2087a7dccfb904d6411a7a7c4d71e9d411e7dc904b20aa28e434b81c5208e3da2830c67b20bf0c9c31787690e2140de07f9036a0bb08441654fb9a096207c40e8a3d20ba134c0e283e707b2238450c80b91f323ee40b3809b013a196c7ad502b8d1a40aa82eca3d07c628e2825d04b20b7415c51c868d1fde282a82cc1cb09d5415e1f18a3d04d641561f288e0a0a7011c1a550518db61c8a827c1a7024d413630a838108dd412e186904984ce09a44708a3d07d228e47ce904788ba282a822c6250911410e2638486a08317640828426a07f042c154503d89f60a1a365c04301410a0630f814105020b82362c6c50d9540ee69e82371d11405e3788705202e092281cc13708dd40de07e802a9f270d6c7c950358332069c094503382160aaa818c52b069140be80a8326a05b19ec193502b838a12ec2755029827e121a813c54506d940960d080d2a04728b4810c48b096e28cc512860d07da18bc235870d0f05407e0e684eaa03b05243128486a03706d480cc685064d405e32782caa02b1ae438b50138d0e0c9a7becf7d02b540460778128a00b020c0534fef83963f8e22e8f689f7305f42754faf834e04b23a4c7690e913e8e3b4862e9f273e4c5164fa1810a3e5e0468f5c9f27111c5124f9183261d627bbc59707a53d8e29290049e9b165c2d6444186b611023c6c0ed0b7e0a223c5c00f003604023c4c5251efd1e1e0218f90831b17540c646b380661aca3c0c51f1f2d1dfe2938f8c8ef713347f74777806a3ee23b7c1dd1fc51dae2698fa28e9f074c7d74745846e3e823a0c3351e991c6e01e8f768dcf149c7c941eb83a607aa1c4c03f0dcd0ca60ef8f6283cb074c0f2430f861e0ca2124c315049108660eb8218842f075c10b4359866e0e22189c33506b10a66189829883f307540fc41f783aa07da125c3150495091e18a824683cf074c0f3427d83b209f213cc1d904f10c96187832486470c3c1914321861e0c821f8c33907e10d5e19a835687df0ce41f743f586720fd2237c4cd08dd11ae266846a8e331c6c38c41938e9e064a363c74f0d8d1c363a787408d731d3c35c46db8e1a1b6a35bc70d0d6d1bf638686fc801b1d14006473b8e8a1cea398c7450e611bbe3b586ee8e6f1ddc39b47698f021dfa39fc7810e7d1c1e3c087068ddb1e0437647578f121d5a39ec7890e791c163c487048dff1e2437f475b8ed21dba385c7690e151d4e3bd87528d3f1dec34f472f8ef61cba328c78b0ca11d663c686508eaf1e1c32844f58eae13d23aac75509e91d4e3a984f48d9f1d6c27a46cd8eb213d20c9c6cf03251aae3668192801b1aac00646a38d46003234fc69f0019133e0258f5885930c4416442cb86220b2a236c4cd08d9108e2678422884b133c2124427899e109a1f9c33907e5137e26584de849f077c127435186760d427fcc4d51ff1397e0de8e5e9fd70c647f54f6d89aa3db2276c4d309d91a3e18b868e9e5b0cec7964fd986763f627dac4d71f693f3e18c8fce9fab0d047ea4fb18ab23ec27c2c33f1f093e1e19f8f869f1f16fc7c74f61867e3d827cac5231f293dce19f8f72a01f011c7bd434d86760d327b7c33b1edd3d0e25c8f4284b70c7412d43d589b20f5210ec1df043908860ef8220843f077c10f448189aa12021a4c33b06910e6619f839887270cfc1c94391867e0e427a0c1e11e810f3e26c83ce879b13641e643d389b20f4a153c31b054d0aae18d82aa855b0c6c15643f786820fda170c31905c10b6e18c82da85b30c6416c420383ba080a111c1df04450a0e0f08282850f078414343ff86820ffa1fcc34107f10db619e836c8887135c221444189ae110221fc4d7087d0a9618d82a485530c6c154428b83c20a2a142c1e105090a260f08288844b077c112436f867a0dba1b5c33d06d50d9e19e836686d30cf41b44395867e0e521cbc33f072d0ff61a083fc8877135c21d443d89ae10f2198c317066113a626984e889131354244448589aa1212241c4d50905121e26a84869e770cfc79d44e789a6139a272c4d309c913ae26984ea9fef0cf47fb4ef185763bc27e9c3411fa53efe0ef8fbe9eeb135c7ba418983c206227c1c31b1f051b2e3658192a01b058c0d8500b807e0d12804c0d91f551ce63a787388e031ddc3805007827a05fa802c5cd20070d143908770a003035c7d5424f849e02141104fff8d821dc27fec5430c050d4629583509ff715e42bd85129ff3051c7b64ff780ca15141b740bb817e02ec015434586660d12778c31b0bc2042c1544e5f89961a1c26f4dd99bb2100c20b84151bad376672f8411081a376272fcde9083e3bc26d4c61b0972190a1fdc34107f536966d28da9083e397a6d2c411081a36927fac2f11fe712947ef4159836a0b9c09981589fe310447794fa7883e104477a418d8cfe133c7f783ed0e7a1cfc3c487810e8e1cd47d3818d08491b2638d86c89fbf06f47ef4fef826e18541f6846c9fdb071c0934feb8c3a0b6a7f4c4d709a6118a7f3c31b02160a927f2c13900553f8e126821e9fc3195432e863e9f57) (ReplayFast.packedGroup 6 0x2e5c59d817b0c7e0c1a59dc56d0cc60c6432d8ba10c8218ac16289f295bf41fc5db851d15be2e9402081eb0db21c841a284151762107c0918b3a962305e47954adf95be2c445dc908d176e1474336865b033600cc0f586d90da61ad47a590ab00de01645d4837117623da42d685a7146e113451150ab8b4e1542588c3510096011c18c819b03460c5c8558b11174218f40c0830496232cec588819b03460b8c0a7823302fe24ca855cb3b16220c640cd81a3062e428c5d090a982fe053c852c941127e0ba44a550a386320c5c18350a18be604e284ec08104393dc607b8f7103d542368188bb9176e19b432d85ad0b4e282283fc1e3041941e601e9038a0eb3dc43af4fbd8a6e3ef2839c5ad20b70c7418b826ea09310a47e850399f5a1d7a811c6c101ed40863ad86d6a02b16cc2e6501393ea0ba44f54901920223e647c8a7307c223fa47cc3e907ba23e2480c90114ea0f7c5444fb987da0e0424a8f0a9f2f16f4839460f8c1e18ba7c9c03d03c93df634b901e9eb707342764ec98d3e1aec07b4e91821a04a26d4c0330a4e340e0378bcd8d4e1d7a561c1490c4a121255ec0b3016a00aa54fd015061d1dae0e7876a94db07142744a69839a3da214cc5d9020a0a6252ac08103be3a42528c1b7026a124c0aacf7d09bd054e0a981551a05289608b844281cf03ac07381b09433129c25484a112d123ae50c88eb125128661f28a2493b719ec306849b20bd24b618c813d0361246e25b84ea91a303042cb908c914f04f416f474b88ba0d3a14fca9707be246a13fc27f053d1c5681588d1125a234481581c10e2a229c4548ac3138e294426c80b904be099c4ed874b14da024404e809b037a2a6c4878a5504220b9450c9013157a1c4425c813f0dda08f41da8bcd1eb51c5612f83e32056270c53480b911a21d2c048809b0ae6099c38a890f153708842cc90a894d340ac53483d9153529a61f18a51a056234456183d7153d29062d080c307a528f60658912947309bc519c1c306060af43474989859626241934a2d837a286610882e50c2a04dc80989d9859626263838710924b0204377471594d22b0c4e189d90dd62942377c56104411bae2c682e5042208f437586ef0de21c54124818f2031234613588d0921f0c0483c48f5837a404a468ca19145a2344475c3d7121d234650c8269145a23d4130868b0b2e16b42cb81bd11a22324345856d0af22624475821105ca404c38b87110e1a1bb411e83b707423ee46d489250c2a40e2516c3e51431262630e830113112866815826904c224a45348a19144b0f6c54d4a19a056276405581b913861a2c2cb85ad0ada15e404b8a190c96294430e8989827a3f0c4c48f970441192e10882e50c952866171830114a20844325c23d0dd61bbc37887150492192c19349ff87ae0f9447c492d93fe24a41f1892c941704f47e749ff87ca0f9c56149898342093c16f481f903e050c141494980ae07e240fc189103e0a12470c60d0c5d207e2de8484903b0384141469b86820cfc241446d826a11b2235c1a1090d108e2a68f4b0e3d04e64a4842308d63ee440f881d2142070434d8a190172165c1e98a0b06be1d2c04d809d005604e407e81828e9707047cc469b9292108c235867707ae28e233bc1c5209511ae2118949147a11ac34d88e103820f8c33b8a388d3711ac51e842312920fa451c81c50cef40ac2758a410d363b22235ca3d084625247dc83e314722894235902b148111ae31381130ade12b477244239292122c84e88e10cee09b44ff89892092290481584b9147228cc51283d7037a1a1c5058a190172165c7ae83d306fe0d4c1ad8a2d07da111c26f874b0e8e1cdc39e84230c9a11aa4c4d09d11c219dc13689ff091625244c48a41205628e451283d71fbe111c5058a19145a02e42cb835b07a5262633b909d11c2262413689ff12920704245867b0aea408c50c80b90b2e0f4c8108a391fbe3e4c5055021a13a23844a481c10cee09b44ff867b131215d48118a190172165c7ae837f0d2e40847b484551459408e1eb8a0b147212dc2768a3308a20e048114677929242744708a3d07c628e48158a410cee2624179907e8cef252451e83e3147240ac52084b7146618342b78677144a282c2458fb90c5e1e0c3c2870d0e32044c22e8f9d1dc627fc2018327031611b282bc04706a141261368ec89f370c6483a4ec993fe0bcc4c449f19b9a107c76449499f72252482489ff214227c482b8a39039a13ac34b868d147a290417a84b30ade044c77249f1a0b6122c4a4904913fe06d47dc8a4105ea19ec81687170d8e428c51e8f9b0122420c82a8131026a27c4519862505be282c852808121420f5c50c8265019e165c11090a98ad63d72853c54106d93e6e5058f9b214b426c51c4f9ba1420f5c7cd8a18a147252482489ff036a290481687110dda19ec17a848b21423ee41f183d90ade28e450c905f039a182c307860d13e228cc0a482df041e3e64048823d1311428684e88e0a13f1a5c82c509d87ca28e41f38a3d1416426e34b8feea13311747ce509784be088284ac68d1fdd424e1358112a12314b47a3508f837e060a846c35f07a5422e22883f68c8b1914844c65f0b59421e3469058a10b1c342375083864e056c3638716a0a341441a25081821a110a2dcc5b90bd9044604e8110a0ff099c4ff507d8272))) (q (ReplayFast.packedGroup 6 0x68c59b8b1f16322c240bf80410a522dac0f486d10db21b6c360827480eb0c4c0ea8319063a01d213ac0d7066624f462889cb058a09d458a49cb8632107c4f642758626075418c831d062e09d417389cb00eb07d40f986cf0d3e154c03a822498a3035c0784b6b844e08d458a8ba116652cde20089d716d62cdc1138c50966f275c5eb8319174a2cdc5e14c51974a2f0a5c6c55f0b092dae5b58319062e2dce4f689f705ca25fa5b5cb6b167f107c59f4b6b96d62cf620f8b3c96df0ba44bc4b3d974a2cf25b5c319044e2cde162897694e71c643bc440193ae2dbc5bc8401166e107c06b8b7917223eaa200c31908022ddc4eb8b6f16f22c345398b73174a2dac16289eb170b048c1be466f8d020c3a200c9d716de2de45398b7318a22e145868401063219bc18b8307060a05f47a18b8d217e2e4c8588b8108ce287a85fc6630cb615b431f4c51961a3144586840121b61dc42d990bea1b71b0418c83170712053418250bf8a4a0c6418b85cf0c4e0c240be83af1719100685f840f08022cdc0918b8894e72c345398b6f21b62ddc189828f06320c6c18b89dd13be0b944ba50db881a42fe5c28319062e42fc5c6817d060942fe20d8c51966e010c628493d86320c6c18b89dd13be0b9c49e4c5182ee160a539cb6f06260a3c18d89e293af29cc62890db13ae2c32527c6c301ed275e374831906360c7418b8283103a0a1400980d5004214241128b6b217e0c1c5c28b79166e103c33183190cde196c18e8317060a05f47a18b8d0c7e42c45c08467149e275c10889b2a17f2e145bc8b37081e00fc2d78b7721ca42fc5a68b92a1cb189c2e78771014e1b040a68f78a1b70c6418d8283050a004c86cc4fb1e8d42fe20f803f06320c5c3158f8d13e628043b882e7217d314628c8525184129ce0f18b9121b6435453986e916c2314402090d8a1c7004c01080a2a1c3006405150df8026008405050dd8042029a86dca73184143663af841101b23eb27c6c4110b623e3286bd0ad0ee52d3627d8b4ca1ab0c6c18c881c94e70c6418d881d14e5434602b806e982b103457bc5f50b9929ce60a86e915ee2d542068a7295ab07c41064a7380820ccc1898ad500ae29cc3bb50c9808241440f54af7982a010418981eb0dd2432457b805721a130563748c1906722c7c189853903aa0c6418d831d0506207414280d500422d242d78509007a104411281eb17861b44397875307e6155c2ac8465184a42c460a4c3786320c742b08c36a1a71b6c0f54f7380b23dca867c5371f15411e36c86b5208d433629b80590b4e42f603690b59f8a152a839cb1f04522f0a7b9c3c506ad000e1628002979319b432d9072964b2c545e48b24986b14dc2a54adf80ee01e45e18bc9182901ae01a806b06890c4e56f820506252bbe280858486270c4c5778b919722147428d8b78972330842948b9095df0c4c5778ade985f16942c04c1189ee14042c04bf38c5a173a5edc55f1ee52d36284858495f711c41fb4aef95de2de45c890bd16de433409c85f30bea2e245b981231f7a2cda577d0b50cb619a457d8c3518220ccc0208bdb0c02180c577875f0db21c843bb841f02462d325edd0b5217a2f6c09c85f30bea30bc5f981231f7a2d3257dd0cf15f601043af86d90d6a14c458150cd8cb619a410486029f7b107c8004afba19a2bec2f780411f7a1d7a57dc04102721d7c36c86b50e420d1429885f3083e2bec0918ad4a19b010432d86690c0604e486685f515cd434601e8d02a19f2bac01990cd80b2340a7dec6d31e963ef2865d0510ebd43262079050a18f103c7d550bd86320c6c18e82850506140c00d8202986f02041124c298d9e1b6c0f44be980b21a9a5e4c319063a2ef62b5808d044929ce39186b700dd0c4e56f90b506320c6c18e90bd09ee145427c84fb0a5e14ac10180510032006c112828b218e0c6418d828b063a08945e48bdb16de2f945de8be9066a14dc0e980330aae08ac0f486d11eae1d4c18985b114e52f463af87318e620fc25e4c66d035a30a45e48c6107a60e541cf8c4297930cd42d981d906320c74112853721923d5c3a98c370e822f441e18555072a2f22864c6d10eba152c62385a71725311e01981ea986f14dc19a8c46985319b40d68c3707a60e541cf8c28988f3d5c3a987410ab2155c1e18395188d431e5828aef16062b6c5718ae50aae0cd429b81d3045616cc3a986d103cd4316834854aa187155c3a950c1801e0d3a85fc6c101f142f656f81a903363d6402590bb8412049a85cc5270ebd41ae28e906b03d51a9e353806ea16f1a9c0f44bdf81ae3dc2398c7310db129ce2108fcd17bd27fe00686d891ff27fc53983db11fd42d618d831d216715140328202a163157c7b050af80320282856c6db0ebd423636d81e6a0ff11c47b05047819601b25dcc63d02fa0c225dbc5f3082e17325d8c319063a15841a8801104491ba618c831b043303b42df828a8007000c00282190dd209f25d4c1a90336049a5d2c319063a42725d0c319063a411a5b3c0f71ffe173259dc17706092b7e59d8adf16ce06a40cd820b024d2e6e29681ee96772b7c5b38049167642445dc4b3b96760c64331865b062e15b45cd8ba10c8218ac500894b05ce27ca5cdcb3b172f0c6418b830496770c6c18c881d17362b7c5b380490cc6196c18e83171e8e13e4296821f1772) (q (ReplayFast.packedGroup 6 0x18940a482de8ba719ec306905e8b1f019481344698d22181a1f7c68b0c110fae15b82aa8787065481243598a322eda1aac2c304450d1e1148cb680ef012c1a380770772327213ac6650b5901de026804b190604541a4802d00ee100c2048c9719320dc46488c9b0a6e09d464386bf191a08cc29381e90da63d2c2b08b5084eb012c2018c9706e2324464d85370b620134641852703a600b419c82291852012c016804d1906100c64b8c9b06e2324429b84091932045400885530ab2324c1ca83c30b0a18f464686e70da21b4c7ab8f4b06ae016c64285270a9a17d41048c8a80ef16c4026804b19060454016800f04ea321c1f58077009604542c2863d076e326203bc0770452154c280855f19260eac64c863d06aa11a44db4355992616c429381d308ca0d5436881e886ab0ce4396872f0ea60d641f783c306aa10841b78c9088d30b8c2b685b10a4e074c5698ad7067226cc23481e90da21b5c7a887530eb6085c2e6858f0cea174c7d1865087d701340258c83190e149c0168c8d0dce1b5c3ad85cf0c4e16142af83a1192509d6026804b1906149c08a802d00220fac2b0871b19260e5c23282750e661b6c3928c8d046607a2392c5610d7e2b0c11142758ac216c413a8c890e4a323416682228e4b158429387248e3715842d8804d0096320c2938115005a1c6c6468725846607a436b875b0b9e189c2c2471b8d7e0eac64c46bf8c7a2f921a3c115009a00b400883470d7e1c6c39283a119491c9620885b101b2157c1cb846507e61ccc3618a4f0e4a3282527c14f1ef11c6e02686bf0e351dc630d84808e370edc65446bf882216c406c8115005a074c2938a4f17aa3de435d86bf0d821cbc36b877107e61c6c2e782290c4e16142b0855f196a119c6594bd5949e10442d8811502a22f545f28cb50e9f08a43a74be58ac216125eac52703a6189c2e787730db6026438d4a4f805a293a5aec5610b01293e52790b896ab09343774a4f8a4e10442d880d9149d2d46617854a8f0314740f447258c7a161227ac55f07290d1e0168011068e01345a84347882216c406c8527068e33cc7ca86d10db21b5c39786c10eb60fcc7bc87810b9e11940a6872519dd0d1e29384110b6203641a384f519e207ac527c6d10db21b5c39786c10eb60fcc7bc8dbf0b9d13d60e984110b6203640a88f790d761afc39786d707e61c6c23284670452339465b83f58ad60e5a1a3c41101b22d5208ac047009a012c0168011001e0d0c2958347022a10445ae83f5193a0ee46324125824a04740d843f589f213dc27a83a107720fd23bfc4bd098e1af609f848887eb36846f385b1188e0e5c1ca86d10db211941e18f570e5e1ad45dc8de106da10841fa80cb001601b227ac4f909ee342467a8c470da21b6435a84f517d233f227ac72f0b620db4210839f19fe0e5c23283f50707002c037411589f213dc01680130022003c08a84f50d7a0e0c6848cf50b62311c3688f570e5e1dfc1cf8cfe8eff0e5c1ca846507860fbc5dc842106da33f2398c53900ae07da1c1c4fb09f2145427b8339077236842d881d30e62378402c83830d621b44036809703d10e0e29b8f570ea62ee41c183c3072a379a398c5b106da10843988db3149e0e843688de70e5e1dfc1cb47318b62036c3988c46949f07a411982291ba636c416682888eff11941f746bd89f613e464e8c8318ca16c47ca86d10dae3d44397875b0efe323435e8c8904ea11941cb83ad19251af614482c3059a293c64344f589f2145427b802d0022003c35e84f516c3319c5a8c3b9195513d62d880d90672074c5a88c8116c20fc41f9842108ca0db41cb8c7518ee14dc2aa846709ea31f43ad86bf0b9e3de45e8c627029a13125a8cb5116c3434c3994b5196a216c406c83f308ca0e5c1d08ce48d7b036428a84f716c240e427b86bc977314dc02c8356972f14dc7b94a4f8aae08c47dd46bd81b2293c2d880d907e210841b680f70d7a1a941dc85311c752dae29c894896c316c406c80f70d761af435f872f0d4a1b5c1f881eb08420db42988d14870b14dc2a6411596ba13e428a84f7005a004400781151ca233cc6c88b6b0b6203640168011001e0fc41f9842108ca0db41cb8f091e32016403c8b60822b16c406c84f90a2a13dc1dc811518fe2e5c5b08b6b07e611941cb83851af92e5e06c80591aea0db42108bd096d742b43994b6183a6036419c8ec8949f293c3994b5d9bf20ee46834b559f5a3e525a8c2370e9d2d16086843c944b17ac5124b3f808207a259ec039006631ca574c0db04fa2ba40f449cb8086437408040f186320c5c5dc407b80f6272c0788b489613149c2d9875f04f62ba637b86d081e3275c5eb80d7080200f418c8317060a05340788b9120e9272e03d840113ae2ba458489d71632107c4e54ae995d22cfc5748b3d168a107c5b04b45862614e45a2841916ba14a40208333062607542d9840d0ebe2d5436887530aa6156483f8b50968b14a402080d70ebe1b643608b97029a03c259bc1b521052ba659b8ae917c92cde4e58b6115d314a486449cb8a5201043af893d81ae3eb207cd07501f109d606d85b507e501ee20089d704ea2ffc58e807b0762303203dcb45008214a45ea80d70ebe1b4436c872115d230dc5e083330626075402b869f00f6300c2af8345081e106c602907f181109d620089d70336) (ReplayFast.packedGroup 6 0x82c301846717f617d41028bfb0356199c1558bb5148a0a3c5f180e1207a41b2233c6670092082c0d5846720da13ec297820505562ab459a83bb16412ab633081a502ee0c3418582670d963dac010828705c1119e32c86670416180c1c484d3155a2d442338b5b169e2b1c2468ab896b70e242fa84091571119e5f68bf916b6119c5fb4b5b97fa0e243358659185e2efc2d6822f0b4e2722556c20b09aa2b045a88b4f08122ab251ecb5f12162d9431486610cb218fc1c48667147a2d6c246820b1686180c2fa8ab896b7082c1c486590cce13545a186030bea2b0251ec20b0712196426986671686180c2fa8ac692170a7c4d98b9b16151a8e13580a48aff09ac2bf429f853e1cb41dc829f16ca1a8c5ca84d509b20e4427c906c8d470a7c1c486a30772242a4b3c4d709b214e429b8966921730bc4858039160e28f4823878096af015c3594ad384de082412d490b846e08a45e946a38e5a0a7a211c3c50a750a7e351829f08462b4c48583ad16b62b4c5ab8b8296d7145c7c54b578712325c28b87810da63d2c7c5490b8d460a7c211890b15a62dac21186a3053e2d5a5b5c3bf182d2d6e0178af516af0e7c569cad3005e2c1a569cb0718920e2451e8079066e06ac3338b570df22b4c5ca8049041608145fe82ab177607545b5869f051e03545f590d9050d2b4e28e81e90db21ad45694b578d622b4e0378a3d89ae136402c805712cf30e47fb8bba88470a7c351842316a2315404881af0cb2134c26b819d0cce259c091860118b62c1c06984031479259e5fe83890cb2199c484c6030bea04e2211c6a316a20e2428b8237075a325c5c1820b17ee41b42fa852f08462422485c04b0a5e3d1a14fc6a3053e259c4854ab18a72152a4b3c3b3190e134c26a896716f608cc5698c0092cf078c558490b8d46242c4d98c8712cd2d3e2fa8bf8968315841114ab193662dea485cb51076600e41c4851d03a6242c6438c17183632445ec833700f2036c2da8c230da21bdc34f875304fa154c2ac82c3178a1dbc5d3805715d92a4e29c853713732da47fb8b7e9217321c48589b312cf2dec1d38b829217321c1c4851d007207a436b875b15ae1964333890b0c06259c1d38c3b17ee16c460a49678a3a135c26a8c1b17e216c42fa89b90b99242e28e803903d21b6439086b515ae082448483a715da43445d349099876305c57a8339081a1dda393c1bd0d0e0c3c75d8e5e8d472d4c351829e8e3743041b446a3833a06940488c0502fe1c6c1d68b64853f02440ce81a5053e2d7c5a981810d460ef45a546a38712196426986670d462d6c30085f308263174558849312cd1a8e3518b5708ce02440d7819d09aa1c9c56c80d318c91c9e04881af033a135426c8371169e2b640698c848d470cec03c833709ae13547c78b411fa60fe40ec850301aa006c7cf8ad9169e00bc1e280590d461c9c5dc429f812206bc269819d09aa136460f8c5316a20a7c5498c29186e0dc40698c45185a2be41e280cb120e242c2468908988b307c2048c44986f19643338c371fd1311660f829f08ce2a4c6318c2996a2196433386011852134c20984dd156130a626a8c4d08123112549cc1f18a60a7c5a88a931851319606588fc985302441c485f3189a10246144a938bde2d441c484d309ae118c091837109aa13642fa8bf917ea102423383c515250a7e1c48c65053e17d42f98bf7024630fa632c6590cce30dc300429f96a230ec2048091035e134c0ce84d91562034c14f4c53983e314c1de8c64992f135c26c85390a6e2eb47fb8c2a98cb0e2460b8c650bea048c5f84c9189ae136429c853719132e9c7fb8c1298cb2d4460d840908ce318e32c8667186e3172629cc1f07121964333860118a6305c60e85f3082631742338b511835317626a8aaa98a70ef460f4c3189ae13645d98ff7186131162338aaa983f31046228c87183d31161d68c5e986f048c3014c1f874e307a614c467035e134c0ce84d509b22a4c55383df01a62452611c51d17d300e40f44be781c20a2259fc529167d14ee02d853b06ad2d8e2d88be91ef12bbe023835115dd2cc626b84d507f23f4c00d85031f3d1aae39b86aa95df198432c84d309aa12f425f817d0c810e261c48c29073e31122d7c4f715dd0e2661b8b3118c6135c26a8c8918a60d047c78b5107f23f4c5f38b63002603542d784fb0712317420e8f59184614947d5438989a6135482b8c65097a12fc6118627029a14942e78fff0711322661b8b3118c6134c26a85b11912317482b84bd097e308c313814d02f214942068b63007e2fa407d4c8998523114233840909a6135426c8aa715260f7c1ee891504d62aa2642c0cb078a242261bcc63186e31746428c87184630a41d38c44990f14ac2674c85812231de269819d034a135425f871b02fd319626b84d5083e10446118c5306a2004c1fc4c518a060a1a61bcc2907563112614c4d509b230a47c38b30985f135426c808d0ad60e62614cc290e5a318a614c3bf1806308a602c4d309aa12fa601c4d509b20e4c1c8801109f23d6256bc4d709aa2b5a5f4cfff0b9d02c6058907097ab198432c84cf02f614ac3204bb7a16e01ca5a8c4d709aa038c1fc4ad786823e3a569c63d02f61302527cb231fee2c4a4d9c52d20d91cb626a84d90e4b157c1c8471b89a6135431e84bc8d7f25a424889608c13)))) (q (q (ReplayFast.packedGroup 6 0xe946ad4b6396c638bc1d68d1296c70efc1d28d1696a70e9c6b34b3d8102028a598c17913952c4e072828696130b7c4538145014d183633d860c95ef10445b14ae98b6a2ba2578c51915ed199e01e8bde84ff018413f418d889606321a2c4150689124e249866687df0c641f74ae18a2e433a566c13720992b2e019878087d7042c1f54ac180822cf248dc1c512352aae0da902c948b03bc5224a9781723dda549c4d51e8529460f081df13730c1c186813d05c1259e023900489e3104427843458a4a0d12486c471072d242e06e810091c304fc2424889833e065c0c0478380be06c23bbc1c1016a06c23b0cf9705111d160ee833d0a8a02a2394c56b011a12e41cb47218b32144a38ec65f1eb911e60458479072d1b9604082228d87195c32f863e8c1b126c30688e113b61e0c0c590848d7f070c1984667826a06dc0ad45f1836a4152298c52f1fb113c601e8b62899316cc13d44278e5a0ee462f43879f0e30fa07cc03d01f10d5635f8962851b13c414f42178cfe29420fbc7290db10356018853080ab16b406583c50b4e2432029c05503ee014c28d8427009a14547ac405380a62eac02a820503ed014e598821700aa07dc02484111662085c19e835500aa07dc02480d515c200c456584d309ae132419c828d0bde17cc2f88c3108c60dc421380530eed0a3619e835509b2135c7fb86590cce0a341608602853714bc026890a851b00242a684d9152e1354555888915c200243ae87610ea61c841c38777175a300c21341f789ae13644dc405580aa24240fb8b51042d07de02a829f03ee2b84019851d03a6002419c85b1051a2eac14d86ab8ea63dfa14dc55315820a6c615428d86720154146890915c2135c26c8ff70d561b0c36c87210eee321c21346c3988e2b82355c5b10672015414f81f70a3a074c0048bbb0d861d4c3ae86aa8d87154c2aa8ac117591aae28e80091f162eea213c4d709b23222146c29f03ee24245a8821709b2135c1468ff7081210346198aef18250a364848b51042e2eac201840d18622e9c1b88c3680ab2b84019842700aa104410b405581aa135c26a83411f1e0fe47e980550026006c2818b09083e3e7c1468c131756403c101835103ee09041268c390e8a2f1a213c42701ab036406b80d5042e16fc02a442795c200cc7b843f1a18a1d7a06ac4d709aa035406c83ff042d0d5626b84d50b6216cc10b8f8f00a90a6e2ac8329178d081e01e875e83b310442e640f38dee07643a9827d0aa60d5202ac4d709b20a6a029c71d0e461cbc36186b707e20fcc079813500e601bc0d9805500a61aac21340098a6e14e429989671862081c648836717560824004436789ae13641b88366840f2a4c20f8a930a6e14e427784d709b2081c7fb9001173a2b5c8048216840f2a4c01f84ef001214dc29c83450e461b6c5d5875f040e1b92565c4d709b22b347fb8aca952714dc29c896718620024527c1231211259e2228a4e920305e425f429b97ba3fdc5ce421789ae13645d78ff71859002629c853705362b840048ad709de14cc2fa84f1053e01240fb86e500661d7c54986d90dae259c35a875b20ae2bc410b8c91081a30b2278c0ef1fb5085e27784f315ed00267ed81ab0cce0aa429c853709de14cc0778a450dca2b84019875f0da21b647a886b515e22eac00484d309b201bc0398051018e080c1308900801314e429b853301de29143728ae100662bc45d5829f03ee13c4037800900a2080c120824d178e085c115896720ae0dda578cf9f00a201ba570c4d709b22bc47fb8ae0952713bc3af86d31e9642aa527c5370a7219643338601214230c214dc4d709b22fd47fb8b9e83ef135c26c8a4e83af0a7c1c484d709b207dc29c8537149e0e240fb85390a6e14cc0eb890901c22a4c350851d0cc2069416f881d05362eac5cc8ba31f3e089c0288ae10d4f079c01986a695270e2429c85370a6614745498bab1f3e014457080331a0507de10481f695270a6c7a08509065107de0eb8909053e0e2432c8667024618045898b53124a09045498b690066015c03781f70df21ac25b4d0a115f92d4e15b80e10cc2069440e86a105bd2c4e28e8b1316562b442f98b52952742845d946dd8082432a0ebc90900920a7c1c48b0f0dca075c2b0892504820ca45b486e50a32048c5c58add0be6015c2a686dd03ed1b9626b84d91525075e26a90b117062db42ac81d70a322b5c5c385b10672038436786e50d42038433081a505be2074144828d0536140c5b481f900a2016c7cf8b7e96cb02041104b5b8ac20ca25a9c03300ae3f22395c6b70e552d3e01980571a052d2e1bb8462968f14ac7b74909853e2c2c4848b65168e415c5a54b4789aa42c41cd8b5292130a7c58584d509b20e7c4844ac189aa13640418398955b135426c8f8692133e1c5a9404984160e245228909009219643338603168617d426984d509b23e1c5a98b9b155a05f425f4aad96ca198432c84d509b22d1c320862b15460e045604a458092242451ec1791809242614f820b0712196433389091635242e1b8834e88cf075c28b90c28093198432c890b0c7e28f4485829f08ce082c0248b2d0c522cd2024c1ab0cce08141558659033a41b427d8a4500922ab2522c331169e18a43168b35148a303a5a7cb2d18be18ac6058a4582ee0c32233ca3d12160a7c1c486590cce) (q (ReplayFast.packedGroup 6 0x1b2a872c26b014543760088f58a1b701f40418f5c89cb1a5c27250d98d2e3d32802c1772009434e0218179200943462fc85509f43165c7d086eea19f18ac28f8576a1970fa41f08a14a19330cc5de8f5ca18f0c6c2f0867087eb02341fa50c180ca4302862c1cb09cd430e00a802301453cbe7978202884b025c21250c18a8a0daa85fcf97050942de50690af14092096412880f215f171c09c50ad8b7616dc33850ab83660bdc049815aa10b187417050839ec2188c2b582dea10306e483ac2f3064d17760dc82e5064d176e2ee85db0a2541c63488ffb0bb6180a82fc2bb206541561ad8441034e0f4a817c26f018616848175051871a0f52826c63d0301411e011839680e70604048807a80e301cc0008070a07b1504338452f9f6606021a7c52f069d40ee07f80fd063a02ec0d8813b206d40e60ee825aa05f0f447df825aa0470adc79e4f8d83720c9a77ac10b024d32d677d840b1de930b60dc902f01992dbe2838c2c931325ec4fa82f314191c1e1178e2a8de725dc5b7898a8597012c1a5418f8ace0e420c5c2e504221a142c6818b0492063c0c8898883171bcc37887070e1e0b2c0c5901881f7072c22f86931ed103d607d800501e927fe0e9805703cb27fc0f248e791ce32d2278c52709e12f1628f8f8c84ff039413f418d891a0632290c5290a4129ae33f8a6a94cf19f45334a838c362f121a2c0350689233e30d88ce855717ac1554a0b8602282a540c0d9204529e653c8a811516111c5414d7f9afe0ec41dc839f1ad540b681683b10772352a816ceaf07663562813c2371c0940961cf8ea49d77343475d4a8194f211345404a7994f629fc2258a78a013223c44c83ed110d343668690089ee3158c1c84eef9ca23dc46c84d7f9afe0e841d98eee9aff35cc1cd8d7e9a1b08e411782351a1940267f48d11045634d27f4c2371fd13f4e7158d65045239f2553c49d09522a9a69dcd371a763f4c116840d1a3134ee1198227081a34ea800c4111ad93826685822d1bf534de7048227046634da7b5c40d083e366a6bccf6b1af13ffe28e805900d13fe670f8d59045239ba7f4c2310472381a7b9cfe91ee53dae7b58e0d0462346a7f4c231046e327a6bcce891b1608a472549a187720e7c6bc494f929e26826f5c4170826100c6f54e099c1208b46894fe58466089c6914fd99ac2389c1148e7898d7089c6354fd39c1210347054fc99ff213d27ddc22d193d3eb62958c229c8b39142088d9c9f573d147f64b3f967e14a402090509b7b36dc2068dbc9f4703648634ce587360ec467245218a42146c7284ea78a3a148c2948efe99b7107c2088ea6991f336c647840d1929336e20f841119b53e7e2d985ce9f1f16c42e74e319c6210446cb4a8188922a027c5d08108c53e262cc8f6119513dce635822b18cd3dc61148e8e868f32041a38caa9edf015c0344f6b845640ea034c03300d13c7e7a2812c9def089c77145bf8b7e3be42018ef68b7f10542068f1e81db16fc0764a49807a323a4d0c9a112a925364a6895113320bac52349a194920bac4d0499388ae18624a6c94d05e20b9c4c9494d926a0b944a64a73836a29ca7a1c127025604342314f099aca08dc7154ebb9ace39fc1148e2c9bb7039c1fc4dbf8ae61baa6d9c0150046029a684cdeb081a376a4cbc1dd03b608320abc6c702ad253e4cb894f05ca24e24cbc2f105ce265a681c197034e034a529ca53075e0e747624a539daa0e6c76548f7867a0cec1ba48e791ce0ba417a894e91cf294c173896e91671af425e48b185de23da047c19f034e023c7a242ef916222cc17788e699ff3a5c75183a51d3129ae3408a6a99fb125426848b185d20bd445840ed81da0ff2469c8d502720ac44694a738bae0ac45394cf5832a13aa679c1c51ed133c61af806699df218c1eb885894d719d45354cb592aa29241778a6a996714f41b74ca981720f3a533c67f0d02299a539c68114e5326e05a80668d5b00cc35681e4992f018462645a389ee168a648c6810d0a2a3a2d1c4f90b453136336865f0cd6195c6264c898ac60e52642c07f00fa06c2632c047013d318e02f836a98bb15941104c5586ee0df422b836e98a702240d84c4d8a7e080a622c161014d30ee0078019014d30de42783d7108d0ab608182ac9867159410f4c2d803a0daa615c10b056e3e22328c5030a12168a268c4d1159a18543284c2992660b9c4bb46518e7e1942611c55b0b01307e01986ad15951c862ce872096a73b645a98ece982b005c01280a6982707f403346078582195c33284610c0d10ee1a0833d08751fde3fa87f70a25303e0b480a6980b003c10145f1813217c2600c0c503612ff60db88b297ef02141104bf59f9a12225f6c0d901f1233e25c9028919b23341eb88ce97d70b3410f49d587ca0f6c4ea4425812a24d208bc1170559041608284248e571cac0364bdf85fe0a225eec6790946137a5e9c19f05592f36243848102863f325e3c07f09fe13f404e8fe4978b12d42434bbf9fee0dda034cbcd00d12eee29b906a96db01645b68c34976f00cc5db4bb3829205041fe42ab822e0aaa0afcf191b220e9c77f415d82ba062c0af4baf942e237c1ef8a36975b38dc69083a71c852eae0a482e094e70c9453985fa974f018c218836c9747003c8574b9f8062328a5cec56f13152e660be80a496db3f140364b699abe) (ReplayFast.packedGroup 6 0x35a0eac0f107723162078c0f103ca2cb403a8c0703aa207462b41d58a4e2e845e5831303aa0c6432d819b0636122c27484270dd226144bb87e312ea123c10a81f51306079c40f86d120ce2f82374cba1179603c40f2822920ae2ca2213c19b0cb6122c2748ba1179603c40f2852b0cc6068c18e897113a208a42478b29139e011c24382258abe43942c040d7862e0c6403a8305180d01d62138b5906320c6c18e8b49171200f42938b5f0ebe1b4436b86db0eb6089462c862b178a27cc41189e713a6312c3748be101ae16cc1628074844b2d7c1128b3a96bf0b8c07881e50cc6196c320852b1e5a198c171865b0c82189c5a48b89084e2d6407881e50632066c0d18b2902fe053c49f84f118961ba45f08bb1058a2f2a5a4c0f10a62079259dc42716b20b8c18c819b03460c5c8548b28884f03c40f28427165b14c45c44aeb93e62804172898a80eb01d45e5442785c603c40f286630cb6321c62c86410c5608d44c5422581e2415c0f240f181e22d641128091076231641a1819b03462bac603817f084e053c5f086e91bb22512213c3b118b2089404880f115d6301c5d08bcb058a109a575c3190336068c18b8305209a0c1a213c0f116b2089404883190336068c603817f084d03c61d88c59136603c2112c3b118b203c45cd8b2881e30ecc5c483b118b20d0c594807b044a301c078900518ae0e8c61e42258762316418e8925179608945f085b3008214a411386e7058a1b4436b8ae91ea21d6c6258fb1187a157c858907f15d62fcc62b481d8c7a428a112c6e918960d0c4eb831906360c7440e828505062d642848021044a1d3c5e54b1f8352066c105812c960314241fe4aeb881a1064625847118ad2b7e26b9076948b026459b40d98b6203645b342cf81ba040408d900c85170b3c14549ff833606a409449d98cf604d424f8b368c9b0b9c80d813313b10b2632682c8847f02642ba823e9343015c28d806a8edf08740428c528df7336c6de4279867609e46bf46e1876e0ed46b946ab87660ee477f46a98abe0e5a330c50d09fe16122bec57d1a960e6c6a7457d87660e84752443f9a42089c6a1433787620cda21dc2391a1d038e21d843f0362038c55e455387423c622a6c9a11b160e84789427b8ae615d455b42798a1613f42be427783be40e210cc45d0255079613b8b790a9a09e413d8adf0072154c5a481e504322f5a0f2c313063607922a9c27716f209ec01c8adf04f215341898319063620745eb81e58aa625d40ea827303e61f8c0f24553863a25c213dc54d04ee0c6418b8b1f13ae01ec5d28bd717860b1459d8bfe84f309dc13d827900f50ce60d4819b0259086618d83190432306419c827716f20c4c4eb803915be03644ff8aea8a9b09dc2a6807b04f60c644bb454d863209e44bb434f86320c5c59d427986320c5c13c827b17fe2cec58f427b84ee2de4048823720e62e84612427984ee2de411a8227184a2e845e1427786260d3c5eb820b18422bac5f7853900ae0a3c0fc86e10df609dc2d9827884ef0c4c6108539069e2f5c1058bef051e2bac02b81f90dc21bec264831318420d3c5eb820b17de09dc2fa851904f5109e0a7893e869f0c4c18c831b0432275c86a8c1915be2d2419c80d9082200dc57581d500ae3b2219bc3b3075e363a13dc539051e15343ae86f90dee07e4005827a800f001c5c780f3948a082c7ed4079809a0d3a003c389000e01e458080530a3a03cc1f38b5680f30e2428e8079155a310400384d309b203cc1e280f987c626b2079c0070012152c3b186db15962c0203ccb2d084e0e846204007800e2f3c115822918be2cb45e784d5216231042ac83372246149c0e98b0100661aa2003cc2f1882001c07c80f3165a08dc03c8c5f0ac200f489091230a4e074c7bf8c2f18820cdc37b869f0aa61dbc5da80571601154e16182cd04fa2f8a079c0f92242001c6178c41066e448c29380810aa62f8c355866101e51aae01e85271efd154e040803d185e310419b91230a4e074c16682230aa61aa6355866180120e220ebc52721ae3e3a07cc00716be0a7c5968081008605dc05340078a4e19840d28c0b046608d45968c5f010224942b08b55044609045da82dd15ae313c1c4800901f2075c5fd85f5000e41aa07cd1230a4e448401e84110ebe03e436b82f70d51448606c80d72241448e2d985b122432f8c56b8c4ea23f036420885b107e513b60e284ec8e7f04fc0e284b7030511b624c846c8e6b1cfc39a4155836e05520a3c4571f69050e0a38142a23b0434273c1bf025107360e684e6a2370f348898f5c927b3e4c01e893ca23312d482c51179eb235fa88ac1490c4a0b7282ac719064d1c7632b865520a9050e0a1802a8913067c0d3871d0911444e0d083c9091144460e584eca08f411c289510f8d1a4422886c35d0b3a0f4a885c095166d44260e58f68a20f0f341e78665034e110a882c1a10911440e30d8488a08b1974329860288d70f341e7865f08d533d60a4904495071a3425a8cf5150544062cb8f5ca1ff02e41e950fd8b5219c2872c08321c943ee08990f98d1a29a287bc59721eb1a442d650f1819643c436c86b500e143ce065807098c70f2463150f1807207aa875c63d02fa2e64875811281eb053407a500580864012877c0830086028a876c083014543ae136830ca1d318f408950e782f2))) (q (q (ReplayFast.packedGroup 6 0xdce407848b094212541b987711129164619d833f06823bac2068f0a8b1722741c0887c89fb12ec60a437384f2122c84f4279903609e427e850b06760cfc4304279804a005c053801f04f22f1419e833f195200942858373212e243a1b9c3d9107109e640787b90b8e009400b833d067e09e41ec887d1952028a0c6c18d095a0dcc3ee450f8d1a13aa282c39b1e2d134632e864288db04d424e82f11489007e00f8824878f183c3a48e5e86e7122c34d8b628623194c27541cf88a222420c6c4b3095e222a0a5cd5b0746357a00fc14b003e210c1a08a93171e1f4c0d0833d067e0f5c1e787c882b32eb43d983d70f51052e00f8b8f0f72052c340884f0cfd052e00f8b8f06e6205c0aa87e4826f0cec19f83411dd63bcc1c083ed10dd007e0c6868d20b211b4245818d1026185426683110f720cf419f8341003e2de43e68681026e21e421e8381159a223c804870d0baa3c041e38758826f007c5bc858b09160634815881304ca04dc3e483db0f2d04de3dc87cd0d0206d417381590e2e0c9a00fc46d091600941618029031a40ac0a58813026e20143de8bc30ffe2b343a186c9003e1e842f887de803f40ac19d833f003e3e7209bc46d091600941618029031a40ac0a5881306221ee419d833f026e1f5c3e18bc30f92164426883db0d021e5c3d08f5b003f305400f8d7e826f162c236848b004a0b0c014818d2056052c409868d0f72073c3d081b505ce04dc21e85052136217a282c6810ef641543a141378f420b9c340813706220cf419f850514d232a443c859109a217544338451111d14163d0910b0f6d073e81584fd0a160cec19f8f9d182a35fc2c0801f8c7a3e940e7831709a6143c00f80250a0a2f0c13685a9018a29840d8829d086617b22c5c46d0916063481588130c2a133418887b9110e1f2c2c58bc310da2b343a1870d0d92177440085910eb20f6c3408bdf0f5517763e685f10fdd162e3dc833d068220aa236c5a5031a40ac27e850b06760cfc60a886082b31854363870d02b21044236418d8b16063444a85dd07ca1eba2eec33d152e0f5c438418d8bba162c0c6884e8e7b3f94704418d891e0dcc72f87470e7a2b345e187b906e621b40c688288bbb162c43487b90d02221424a850f09fa142c2828bc310ea2b3441787430b221c6440187f70bba2fea434c7a1144a2d12082c3ed020920a641482b10e4d20ae2ea85d71055211e19d833d06ed162e2c587b9067a0cfc1a0884710d221ec44388a111320634883888e90f70f8c1f387b2908f0f6443d458b908e21a433f858b105e22541f18898905f0f5c18887b9105e33f4442458b8b1621ee1eb88a090d321d41f188788f731ee443488a3067a22a454b83d710f51ee63dc886907ca228a5f7c41f1aee05e46f148699152426c43448a991520cf419f8bef19520f6443d4bef91520f9c3dc4859867e0d047dc47a58f4a0f7c1f488591786219a5efc26d0f4128965e18bac905f0cf41a085d50bae20ba414c33d068220a4512886e8f870cf41a085d50bae1f0a5a2c26d0f6523de5ef868e90bb0cf419f83dd195221620fac2c103e90dce42e844506760cf447b837310c523de5a2844717dd217622288f7168a217422480fb10d109e619f8278968b11145a28bf297f709943d94bf3888a23dc42f4bef90ba111447b4b45867a0d045a24be381262cda0d2c1a50ce12f8611b8e2697af17841534bcf827a0b625e5d08d0ee52f1600b8025014525c64b88ea8901b23dc4064bb5881a1b72429c65d0c81213e13487a0908f0cf419f8ca890870cfc1a091028f431e84429884317891e86421884f0f420cf419f83dd17691e861f487a09087211c84d8842908f0cf419f885307b2211c65483e70f4110f6086843c978b0cf419f8b5f186d2f0e19e833f16bd2ed66548846971f12d43b847cd84be1f32430c5811afd10f619e834108aa10f241ac33f068220d467a8860905f20bc512888c8cff19fc4518683115119fe33e867f1141229643e83d71149070e0e183030d1d1f3612e8b8e8f871f0c51287cc976331c46358c668ee30cfc1a08770975b0f941ed8874971f09843d08b79108e0f844294b89867a0d04086845708792de62d0833d067e030c1ea4b679e42103c6fa46498c923b9473d822b1c5119265b386491c9d2d9e11382351d191a6e09f869a96c712b424a889c96bf165c1e6487f81863d7a415c82b144a21fa5acc26104412d2677990311e452cee2dd83f6965b414c1658180965306fc4964a8196c62eb2530c6370c6219c20aac13309520bac04c81548c1f0ba43074961891e12a425089608ab7156c2ae867093e332146004521872635fa1c7c0bd071d04be7538521025d237e51b83e511bd10564f88417082a371a4f9c56905b927567a58ab08d571aac4ea8d90939f0ec44e749d58d560ec46b849d3a006173a4e7c39f1dd9260e1ed8a6092e30ec476048cd817202cc1ca482393aa233240ec3b31aad10162028a80871f0e3c7ae46dd8a521b722f5c597196504561a581150691045e2f581168c47188c17047e38a8a08247c18202884b109445f456b811a15ac11046e9a15a0ff2274cf571771109e23883fc842b107c76541f588c204aa0f3c1cb02160adc09641d58bc2417a078c2e72035035e10e80bd219101d603a8c5701e20ed462c407583aa2ca403a8c0702fa) (ReplayFast.packedGroup 6 0xae2057c18b0fea1eec0db81e103be00947f587e90266003407881f3015e09b427f850d03ba00546d985811eb2349c72e83bf1cb502be3f5827711ea1c3c37880c703ba09ac3fc858d049602bc3568cac83e7031c26581e103be00947f587e904ee0c54122824304e61f9c0f982670fd61a1c14a8cb9183e3a4a139c2770486099c08bc1e103ba132c13b83150fd623d438b819302060adc15240f183161fd43dd81b703c2077c0128feb0fd204cc0068023002a1e6404f80f104e6045c04a8d44822f09dc12287990156132c18a82c7022e1f9c15cc2950d0e09e613487ea822f132c13b831503c2077408b87f104d21fac34388f505721c3c2da87fa84e70054011809f0f321eec0ee80951a4d062e00681e103be00947f58277042220f4056818b07ca1e720c5c26b03be076c27f850d1b6609ca056c1e103be00947f5871c801b0034056826704d203c63cc87f507d21fe2006c0ad0fea062c05681e103be00947f5827704f209ac3f587910f761fe433f864d0b1a0034078427983c2077c0128feb04ee1fac3dd87990cfe04cc05588f5202e1c3a0e8c277048209ba0c5c0ad03c2077c0128feb0fd102b60f081df004a3fac13b8511004e076c0e881dd03161e4c41e857f106219fc13c88f51ca639a470380c70e1e1bc4058883704d621042c68249015e02b44198cb1006601b43588f570d3e14ec06d8e731cee0d6c7e6457f83c2077c0128feb04ce1e741f482691081062e0c585d50afd003638786130c221bc412480af015a00322eacdb30ba7077c175826b03b613fc28682738b023aea0c5c57f03c2077c0128feb0fa21c740ef827704d61f540ee8e530b1a1e3c13387c7196223d40c580570e1e184c308800d0de202b4124400d83be076c70381e11cd2077472981d11cfa32c429c851d00661b343aa800d0dbe09cc4a4457f83c2077c0128feb0046005404f82930f2a1c742b8c1df099b025c69a429383be0bac69a80930f3509e600a8023013e07840ef80251fd619fc69a80990fa20f943ca4265909a1e7c1ef8844804b0094404860f0fc209dc0ef821104ca1f842ba882084cb198473f40258c1e20843f081e103b6077c19d82d90e8604f40128265105a1f040da849f13b23fa42e9426584ca07840ef82db0ca60b6409e833b10421334245901f052612ac13c44cd83c2077c16c813d099a02441328025104219ec09882db0c160cec3078b370afe09ac2b8457f8cf6418431781bd0f0a1f4438c80fb06460ac43ec44cd8afe09963f08025104219ec0f081df05b2065416d86530c1604f419d860f03b6008c00a809f0baa343438887690c5e122c275826505271f3c24887d084cb18bc1328279893e224a012c1e103be0b64098813d0e860cec30788210fc21a3c13b83150046077400a884b104e1f1c266849f0e8e1e7c04f82790126009469382931a891d1e2bf81e103be0b6409e8db28aff183c3f081db09fe14340ef857f1d75183e41087e10d1e07840ef82f305ee183c5e787c68bab19ec7c68aab0f290ae60f081dd05722f5a156c5d1055916d62ea8756800716d40018ae88e8707840ee81df05b60b6432e8bd28e6b394c6fe822b1cb91a3e1338331857a09a440c8fa50f360fa440a42a783c2077415982a7054a19540cb833083930724347471d8fc2202417587be852b0b1c14982951f211b262268bdc8d8b421418246bf8cf6420234dc83d0676224a34ac79f0f3a0b9c3ca45718ae21f5445589d9112d15c634285710fb6226c09a8b368ae315c43dd89d90fe519fe33f87bb05ce1fa233fc2e505e21f12307c7eb10aa0bb441842778ffa098412f82770a1a13fc2c090c300460e5400a91168be30f641f387a684ef030c2d082768bbb1cd43bd45d98d163d322cdc26b0b0116461148cb08b17186c32142c985920a5a19dc1490675142e2cd825a89fb005c0e380ff206e2af404d80d28963005c1e1809d20f912962d08c88893310a42c743ed85ba0b641b9c56916c90d1e51083e911b50d065a48d81075a3c2a19fc4990962129455d433d836e06d40d988f2867707840ef862505c109e60da81b30f3d0996255862e839f1c747a641058bb2041200bc847039e005c406845f10c609ac42e8866839f211c00b87a501f6218a0c6c6910c0505667b98346826f197c32140298d2a1a44137402581561b14855401f85fa1afa00bc01f04f204dc00b8465213620d200bc80f04f200a40c68137002e1a5c3dc84c519e600940ac83b3067e0d042068bee82b30cec19f83411dd2171c44e83ed039e21aa012c029101e09e45e187b90b8e162a00bc0250676005c19f8fb70b223df433b839b014235ba09bc80f005209e45e187b90b8e2292014c2791786007c19f8341026e00a419e8cf5097e243c0ac80250a160994110433d907e0f5c41c4029901e0cfc1a0833d00520ecc1b9843d881a35da1b9c4fd026d00a619f833b067a0d04774902b101e00a400b84110202375219ecb8f026e09e45e1880f06760cf41a0839b074213f46b48d6d078a21c41f6843d10dd04de1b98279004a0cec00b833f1f6e04dc8158f7d014235ec1cd8d6e826f1dc41b982791786203c67785dd07ae21c42f8839b171204da2f8c77104f22f0c2ee83d710e233bc1b9880f067e0d0478583ed171221ba2eec279178633bc3b8880f112a21d442c8b891119)) (q (ReplayFast.packedGroup 6 0x183e22581388a1b06ac0ce850d01de049a305c0cb1ffd14360798b75168614343058bf08a1b09b40038aef0a19182e5a88bb517f117c62928fbc809b01341a843679ec62bb2162c4d709b20d9c1b884f70e350126136800709a613540248909053e24045874003858a000a2eec5271f3d143e5108a0f07be236a286c29f1635124e2258ab88783128c24689be867724542518926862b09a418342918a1213ec2c0426d84da0e74148426d8e5a09b2148c291075e305a148c291076e415c593405380ae016402942ff801e4382152c5b10b66306c56b8bd885230ed41ce8c4884db135426c8f87180609b461383c1164109b61dd83bd1669099625a901e83a31cf47298d27045237f20c9c5ab21f904c62948041081a274a012c1490c4a182416e856b031233d2011c79b03a2099413b8315001a078401181dd03be005405587e1104204c440582ff0606009440487bf013e04cc0d980930bba34c458b832b032634cc0818291054a201a098c00d003a008c2868507063e04c434286810d0e206409c88150b2e40ac182826d06760e5a098c31f0fc2003417181e103be3e3438b86c70be21efc1828093067642144088131032a124c5f188150916143a2f8d02b07ca20522eec2770422003417186f50e120924327905c83a31e6c3138265218617c42ee81d10cc243622eec6270cc20034171827703be0f943fa85dd109a15d46a181b913b6084434d45f184d20f9c40c45dd812e1fd2229c32b04dd09b63498f5d079a06647b4845b08a60db2132c5dd04da17c4305860f04d20992307d09b07b6215a305c87710ca21441ef9099113d09b62ee85f104da0f6c43b426d8c160c7c2ee860f0d2e40ac330908904d9182e2ee8023002a027c0ef81e1063e00341868305210a0654011850d06760e64345860b0c1f0f6c1f288728c17003427f801509d63d6431e8d7e8bbb1e9c2f887b507ae1ec484d87a28bb709a418640738346066c03945d5858e04a22e9c0630f0516d629d81808b3f194c844459b837e3f740bf458d818200aa2bfc09b013a0b1a2b8c52717962bc207bc52b0abe166a000c001001603da2a8c61b0c81153e03f8c448a7b199432b860289fb03f427e44ef8aa213bc2a7406f806201ba0a1c53d207904162ee8104802f005c0a14111802e044229dc01720f9144e00b90708a23005c2ed44cd802e40ea265c0171e3d11be00b8faa811f005c047440f802e1c821e3c01715790e3e00b90368663005c52a430f802e167a164c0171ff502a600b80a8821f005c08742c7802e3d12015c01700550ae600b8512855b1c4c38787010e0a0b22153c22b046e348a14acd0b046237ea149ce55045234ba0d2c1a303490a2e33d83c684f306e4187427380ca1f8a05fc0bf182509b6528800c83cf11740f3424581d20a2a121c51d040d07ce2cc838e8177005c1208277017506de0208788822f3e2487f40f1895e2a9a057c0c119e102b628880271f9a376442d402584ee202410887e0801b09dc07881b7042202b408b800d004a077c81580af04d61ec486184cc815f07cc13b80f1036e08440ef8117015a003401280af218609a469a879f076e28b473d84b90f5907ce13b80f1036e08440ef8117018e430c69a80cb196106de056800d004a09ac81587f507ca1e62057c26b015b02bc3fc80ad03e502be08b80af03be09dc07882111cf613fc2868581076a39fa057c00d015e03c408b802504ee144401381db09fe14340ef8015097612e42c08f5907fa06dc12182111d7639dc738840f02f236b2121c025001a12ec3fc81f387c61fd20dbc277110221244418a2d0fd902be13380ae822f00340f081df004a3fac08b902b048606dc172826b03e506de1228117001a0094815826b036d0916133811684870034012902b0fea045c1f1826b0ff107ce42083e3107906de42883e31099045e078811705ca1f8208bc331101503c60f081df004a3fac40440af801a009451981d0815b00348158024801b02bc056800d03b613fc28681df0f7636cc0db40af815a00343ca81e103be00947f587c504ee008c00a87bb013e08442b8400d81e207840ef80251fd609dc0118015015e00343cc86950f3a027c10880991a690036057800d03c2077c0128feb03e61fac33f81b503c2077c0128feb0fd204cc27f850d04d616043fc81170d0a40643f987170c2a1274386846f07422cda0f9c0251b6602bc0f081df1fd6076c27f850d0ba620c433f81b78b363aea057c26701e207840ef80251fd609dc01180150f321e7404f80ae81e3003483d8017015a031c0f081df004a3fac28881db09fe008c2868507002a06dc232809f01e21fa40498ebb208e357c1a8839b1ab503c607887e1018e008c00a809f03e506de07880c7001a008c00a809f004a1a340db81f322321fca0f9c1b304ee02ac0ed81df0126343432541b7804a1a340f081df1fd6446441d418b8736357a08bc68d20c503c606381e103be00947f5883104ee008c00a809f0fd602be1088292801b02b40c587f509961eec0db81e103be00947f587e90266003413b831503b607740578dfd1c2a091412180f10ff21a0c14a87e7054e045a078c1e103be00947f587e903b63854163827703ba37f4121824501e21f9c13c84cb04ee0c540f081dd0d0e23d438b870f03260ab43ab40f184ee090c12284cb062a) (ReplayFast.packedGroup 6 0x35623ebc235046e35223eac7d516d108c668f82311c210da6003836900111f561d68f388be33b3c6e985f11d290efe7518d49077e3a5a3e9cff90fa608c481347d39a1e08ac69947d1a14a0bc417b82eb14951f3e10087c88f971f2c52f82ed148d1f3634586408f970bcc1728a4c8f9315e42bd80a90f551f1e319855d0b091f1685a80708f870224111454f8086153a3cec0f30f39187e30f82e08eef1ddc26647c18a2218022f1c68b0bc601223dec39b1af51eee7fe86030bc2080a088c09b02211ee63128baa8a7f059c1ba853f001e028a3dbc00706dd178e0a1836d0bc60b223dad0b31f06163a3d9c3671f9910e621c83c900111ec61e4853e8f5f001c1b647ad8af21a2c2bd86330f5709dc02447a98cba0b4415447a788ae44723d2c45702511e8e20f841d1c651e8620f85ca8f3f15743cec61f05711e6e56f85e705711e661b085468f2f011459e433b86761234248891c85030a04170862507ed1e2628087888f2b0d9c3c9c0e71f9917a667d840d1a010b4e6a985f31aad09de2f485e50571086e1208277063a086c16982c70011121e00b84868f2310bc7fb478f8ace01223c4c5090bd91e1e2f680488f0b18f4186478380920b8413685ec8ef70b4c182477785a6002231cc6330c7201223b9c5fd0bfe012221cc06308711d5e04280c48bef1d5c2fa85f71dc11dc60df817e8edf326c29d46178b0a185c15c47698a22180a3b0c099012e22d23afc11b024200223acce9707363a623abcea10be63a723aac6430cba151c05447498a1a134c2c2443186ee10c41be43ed81020fb410e474788c218123a1c5f51ac91d060f8831304da0a8428682b88e7b01fc60740d581aa3b9a087c1f10626002408783308e5b06840cc81828e1b1cb438689508e5b0bcc178895e8e4305cc0b48008886710cc2a182a308c217b238fc71f05e60bc44b4471f94ca0bdc4a94347868e288a330c1bf1e9d0d161a285f30cc21c7a38ec2c709a91c6e02380a28e1b0bdc52f436988620da2384c0570a7242f2382cd5f078a35722cac3750145144e348861d0af6144402485950a251bd62fa8d1e8dd314ec00446df81c200aa366c0d1019e0022356c97512f20ac409c42078a4e081a34fc56117d51a6e13682868d2b28c451783dd142511f623e81a48d1f08d4341c2331b1519fe26e8c088ce33cc45044145828a19ae0a0802a8cc33d2c27744398872429a32cc08b072d193e1e380d28c9b0664827462f8636042c00443d5838206c21c5c38b0c4244141ea449986e2126230ac0bb04b51846126856a80c3018402e8008848706847c28f3b0b320f4a06acdd319ae3b4402c80d50d621adc3528f570ec61b4c3a082431c5a18442988ece8c23146c1ec8c348b0f14642c340f987b203e22e9c52520151736152816182c200222e5cd09081210646eb456f811200221cac395134e15bc4d543958ae615d45484393872a0e4c2b384848b27149c80a87730db6081a003c0070ba5050e00381428327001c0c9455b800e42fa29fc00713e11436003855a89b3001c37444d5800e2ca2269c00714c10b3e00382ce824b001c09244cd800e1dba071c00701c50fbe0038dda8713001c3b04387800e13321bac00719090d9e00390ac8663001c79742c5800e431a152c00712150a7e0038776851b001c1f7426d800e3e5a0d8c007125906be003833081cf001c07341ab800e3e6a0cec0070f0d04c6003853e81e7001c2c940dd800e3d9a029c00701b901260038670801306c4003c049000e1734576400780920024157826d000e2bbc1468ad080930024157826d000e134c26a84bd097e01245ea8fda809303cc029804881e71354269826d000e12f43138009009200cc15285270ebe1b5c3ad85cb0bea0e2202ac5b10261012600482af0356067409380f301de0a7c1c38b0e801303cc33581af0cb2067426c804906ce002456e8b0f06ea2dec1628c0307120a7c5bf8b8301de18545ca80d300a90dd60798009009214341c4812306ea2ce2004c00907660d9c28680490012048c585860b883e1b72004c0490a1a293c1b3804901de184430a800916422cd416283891646311c8348ae08013002461382c50712182c61c40099f2a1b4c7a5838900122daa308c3670c2203bc2e68aed18062bd430a839f160d18561368c77000d17361b385cd15a11846024850d02462b622e6c3a7077e2bd43968b06870f09b451e800686eb146c7d18b8715ae17c45b84367955a09b40038aef01e60d9c57a8c171706014e29483890012014c623837500d10d9e136800715de0e24079836707362dea1b3c39b0a3a00245768367188e0dd63698f4b07ce152a1b3c0f315da2dec0298068809301241b38375183a09b4003838715de2caa1c3c4d509b20ee41d08c5b0e4a30fa1bacafd01e62e2c1a1852906ea0d4c6188f6f01960e1c59544d78da63d2c61a436781e62e2c57e836707110e1e26a84d907360e1a1b3c4d309b200240298c470a3a01a436980c71e9623e42a54049809206ac0ce812901e62b742938b5115f216c420184d70b9a1dcc36d836701e62b74136800715de321c5688f95160d0d9e0798add15da01041b344d796a22be420186108093012409c861109a6135c309c44d089228a2308c4d309ae112e510844b143901262f781ab033a0e24004861120220122308c03320d5))))) (q (q (q (ReplayFast.packedGroup 6 0x21e441248f391e6083249fc13913fa0ac44f24937827227dc15889e28b9f15d42e7492d83963bd2494c00700120214015492784ee40ca2b7c0850add0ae609c89e1056227d20d5c1ab057124865fb8776922b046c365c3750d95244e070838892231ee42b58cf4921b14b410640d98bea146406c4821808a2082485c0130f651ffe21787d88ec33f0c4a68d4883e707cc3ff44258ec21092479c26b11e51f463e886f2921309d430147e59f9a1bea3e6d0450f9918b6315862d1d850efe13583be8fb71f9c3f246e5974a1f6c3724907810e0e5a480c5850abe131c3de48218146006441048f98af216a410f88010a820a3247ac087001122ce357861d0609216e0bd86c2831f229c304818e8fdf10ac45943bb898e0cda1d4c7ef07520eec42d47ef9d5e3b0c1d18eb88faf16b41bb80070bd508be3eb822f0fdd23ce8168859008a43b21dfccff21da0efa478cfc70a950ea675583a91d4922de7ac801309b122ae1b383f6888f244c223891f089224a2309c00f06d9111e22684471241112e09c8613089522a63158af690b321648128eae914b026404b88b6914705e4052489f81ca0a1a44ec177001a15fa0cec1df008602045d282c70339112e225813881cf039c00447df8b421f7a3f1c89d0fc608d41158e78913b227c72547df8186096a15cd06505711f6602481430bd908be11782351c091f5e3ef8e1e887710ec44e87d91c3d10ee44e87d7087522861288c5c913f38341178e268bbf09ac46b44698bbe11a2144c0e5051122766a48e17046e3a8a19fc3e707c623720d7c33f094606ba44dc2331b2122667848ee69123404c506468f94120f6450146838d06224434746e19dc6169c7704337866e1b8244bc89707ca0f5c4784897930623ca370c6e11dfa0ee46b748959ed638c23fcc51d07e314e41f843e187b20f9c48343dd8ff20f7449583e115390f761ee83e9122103c6078896291270f8c1ec8a14912308e45f0443f9a1a10fa447ccf90742372238fc5eb0b590bd638f89b7133a0bd449b488d9d8a0e846ad488b8b4232ca0cbc3f507a105d60cf819682d705d40b580088c0319a432d860090af05c40b380088ff324bc56283df15411e861eb89ae81cb039442b47998f3202a22e5c7a1083a172a23ec78f0721109e4868509084d039e23e80e681d303a407287f90509221e3c78396910b1a24301478f8ac61e3a441cb0107312206510872713ed159e2b185670ee521f65d790cb11b20f7446e487b946e0f5c50b487985ee0bc4500487390e615aa43bc6890ed11eae18d87aa90eb361c0a78df090e729047b245c187ea44545de440f8cca197c2e0840e8f831a243e04871881e0f4a437c65f07a521b6436886f1c660eac689486f87460e9c68e486d9a2e38bc1de8e3e832f065c0bf40d988220362435c1991f5d0e1e0df838690d315cc5ce48518952214240cc819185116662a08f52847f0bdc11f438b8b320e2a132c68d04c902fe08480be90cf11c427c8397004213ec1fe413183e204c2432c2f117c514be0df852e90c73aa41cd8eb490c312b44b7485f943221444b1485d9aa60e8475a481d903a3ab242cc3b107363ae242ac85510b119e6535867914dd201e006838f0ee11ef640387bc90ab0ebc1da8eae8ff71fec42a83b71a95216e1d28eb690b33b0c1d88eaa90af03a400443c7801a0f1a42ac7fb1d55214625784b3156515462a884be8f431e847f885ca905b250c4fa82f51419039e07384d88f7b20b47db87bc909f26a44cc82b1131d0b262bd868b059202a456f47cf8d1607c418981dd0f9d1e6e3cd8048908b262c4228978909b026c04e802a90970e7c66c43d5861a0f54183484988e612f2423c9a3134a11344d4484585ea24ca421c61d0f99210620f84111d8d20fe3408322907b0ec41dc8d5a8d8b1b14186454784ee151a41dc4f71eb120e6093857f1a0504c618981308c1f2614307898081e7140428485ed01e520de0b386cc906b050c3d7483386f6018c0944831892e26ea417c5190e1120b67db8d6e802f005c241482b9a3a08b470748298466089c69f48279d3a386c1198d52904b2504179894a901b2e8440644b1801a12c40c142eb85d62502410d0db06dd206e1fd8dd88ffb1ff43af481985ca0bc449f48179a92385c1148e6a90270b7c0a0869b05b5204673d8d63045238a2407cfd9101e34f41138d1a901f08b41198e0c901b2ddc58e82291781202e01084f490130a1c4dc47b787863e047cc87b6900f0edc1ce83af1ad5201682b807a90070ddc0a18c5490033e8437787ff80320dba3fec54f0785179e2f385468f33179c3cc47fb875e0ecc6aa47f986320022383c707046a1c1c1158e7c8fef1a2c2d687f58cbe19023f2c7e519551fce02182a48f4b196c33685ac835f12344b6410d80c606bc3d2836e80c7018c086836e8fbb1f7470147e18fc208ac11a8e528fe3147438447e58fca32da3f7ce6b1c2e08ac75142938526380a13ac65504e91fb6280836e8fd70e7c6be47e9845608dc6a0466b8a3a19aa3f3c7e7193e08bc65047e7845608d465847078e0e3842335c03316d910fe75d843f045a08cc7094089899a0224335468f9a361a3c6b040d9806203623f2c22719ad1f8e77b8e888fc337ec1178dfc8fbf39bc1138ea28fbb39541138e5c8fb715a402446839dc61a0c72547d98466) (q (ReplayFast.packedGroup 6 0x1e7c453435f86be2232408c829105620424b1cd05082236024b0cfbb1941254e3a18d488957262c49984ab13091f7e10487df04dd25462fa8ecc874708cc69b8227074634e2461c0951185065e0cb87de925f24bc463c3e507c6231a3ffc6370c621ffc269494f867e4254089494b990e2e1216ac89505aa323a40cc20d03f707ec13742eb903227a417589788b171a3425a858a8d0b25144bf8a2313ee287c342846c915f025c457425984b22fda12ac25504dd23d624988f50d51123e2ad848f1441252649b888092830adc77a49239246236a497c8c507ce2702495cbe71e82042c26a482990522042491c3e51441247e2fa85868977195425d491b83762ff248bc5f51c5523b6295837c91cb1e7c16f48bb84060832458c37721660832072c0e505050bbe25988e485cf22c417788ed05ce22ea486cce700ee31ea484cf5d079e16741b649019eb204c460248f9879a0f3c02e8c4c91e7072c22e8128820b27a44fd89df020a27e2459cdf108223c6a19dc33b116523c629385250a3238d2073c42d0856039a3fdc7fb07c60f94497488d8b1a0f4a21ec43d111923a618c82828b7315042dc469d8d1a407a196c32d0d390f861f0891907b62a52472c49d1575237e14185bd05bd234e042805f018922ce48b892b092e248a1d3cecb074e3b523ccc7991e65196632c879a882b10545024879806a00fc6414859837e0e3c2ea48559412172e1f18a06892b163c7ba90b281e3258424a80f085eb10a47fb42db85ea1f4416d85ca907b06840cc817e9043021c27a480b8be6389a3fdc92b07ce2b122c6c0bd0b191f9602e83d28faf0f4c05e86a8826f195c09b45dd9582149c0f490210bb9134632a84d08bcf3f24392436586ca179a3e6c3f71f9a202c5e647cb88ea0fba3ccc8d707d2281a21ec3b3073610f23cbc119001105be0b7816500111e3650483e711ad0b565a78da48513002416a82888e1b186c59d46598cbe1e62328c0cb1a2119161b38fd08923289c2488a1e891f123c50f43bd87560ef476245eb891a128c51a40f192c203c216dc60901da0b6c16c85bb1765085610a8dce895f23a44728923020a247a24ac495095e25aa2f4c3e9157d16664b7849712d5156e2508495145d15467a08287020e04a229ec0ed0c121e32142c2850ca2156a289c5f31a3d12ee32e86650cd21e6a249c55f0cb103a60748286877f2a942498ab2867f0cfc46f42e99362266c1748994862b0e3c4de40d582da165200fc26b00460354348801f0a2615ec2bc8768803f007c18a85130e1a08345cd89b30b35007e18c80d50d2207541358023077e144c25d85db003e08344d9852d137a1da482281070a121584404451381aa1a4448443ff9f4e37b42068ddc877f0c6406a826b00460efc1ff84bb8af2144a1ffc3bf01aa0c6434881d50a7a4114409856110790efe06a87cd01aa181422f81d504d608341308025097a0efc0df8fc1008a1e5c8228b08877f0354302845f03aa098401284bd04d6029419b43a984d610921b4c17b1fc103561d485e9075203542a881bf1fba0da4826859a86d30da41d4c55101aa0ea434583bf02f61b0c2d643a981aa154434581bf02563f743268ba91e9e0ea40c084bb0fae118a1d4c551137a041c5d481bf1fba19347a78ef501aa070c13580230752083402281ef058e13ec04188cf07fe0efc0be8598877f1fdc06a43a984d6008c2a889bd020e2ea40df8fdd0c9a3d3c06a820d008a07bc3cb82c709f6243c04187e5077e05f41d443bf8aa203540e18b73077d16662e5893681ab16642f48551037e3f742cc80d506d206022ccd0b70b3203542a881bf01fe09ac3d2837d0236165419b459981aa15440df8ef50b3217ac13482b88bd715444de81bf1fba06040848ba90c9a3d3c13583770bd608340228f4709ee20822ccc85501ab03542cc85e9936608322ccd0b70aa206fc77a89bd17520354134909b06ee0da42cd8307169a12f42cc862503250da65cd820c82d30da42f440d581aa15440b48697123616b47a68f711afd05a613a903302d209a4135864486d3107c8004169a05a035610682690aa209ac011817902d205f402289bd058e020c04087fb137a04240838ba9037e19347a78ef5025609ac2cf9101114e216484d8369109e1f2c06a83b1073e3b1242cc8ff18aa12f42818bf48ff709ac011855102f226f41068045058e020c42c45518aa209a43fd870d04d6008c43c870d0aa21a8c19b868b04d616b47a68d7f1ee212d447f48798af615e449382b88aa309ac011870d0aa215ec2bc8927213609a43fd864591a60f9449f455184d21c342a888b30c8a09d4819464586fa1114245855105c61c343458f4d213609a43fd826b127e3f7c44b45518e1a1a2c322909b0e1a1a2c2a847fb8d4609ac2d28879084a426c3fd48799aae352c6378d250a3600d440ec0570a7223c23fdc70d11e615e4351826904c216941be845706ee23e440e87fb0afa18f423c8fc30a3221e41d98cc11cae00bc065870890f314646a58c6f1a4a352401a870907ca253a41ec90d0b091c36134870d0b561a8c135883d2136416421284c5041a14b42c285610abe0c34304894d031520f638686a3041a14b4480418b831622321b4cfdd0c9a44041b4470d90f2426c4bd86a310f2426c135842504d21c34186883d1acd21e635183ba904b) (ReplayFast.packedGroup 6 0x3692015c06b016e2e6c015406b80d602dc0159057019e071c10681f1062603c43f982da81e301ac10681f10626097c05b80cf01e211643fe81c71dea2092078c0b7019e01ac10681f10626071c3fe8f4280d702dc01590570122048c03d811d0d9a111415b82bd0582082440b845700d501c60a0867c80d7415c47880cf00e2071c135806b019e071c135813914ce424c82b809100f63fac3a582910f260b544f6894502aa2882038d057012201ec0e38305029223c41f7869480d70a44074402b84ce00aa029c0f100d500ae05b802b00e21a3c22b84611396014a078ce9b081a3a5a029c04503b6033c0e380c708de020c1028531024e04245d48fdd1dea07bc27b84fb18aa1e4c25580e907261224375893716e603c425f8e9e805702dc3478071042e0bac1bb80cf038e0b6c021811b06ea014c10681dd00ca00aa175c31d063622c216dc1c71dea097c4584217816e01c4067825f041a07c418987fd008e071c41d857282833fac17540718412082c15e82b70282048c347845708c202dc0678091088a071c10b807b025e0494038848b0f9620aa038c0c70c8e0b6c14387db0e6a01c47b786b71b2a388439187a30ba5085e34780b7019e09ac10b81b48283048c0e389410656048c347845708c202dc0678445038e082c1048305063204940a483ef028203c410b812f1055085e4b382ee8283071c195830506321a3c22b80b7019e04940a483ef02820824105812308c2111410b812f0d2b03c44154217823a071c1ba82e308c20244222826b06e2011c64d802b02721a5440a82170f7d1a3e133868e904b08342c781c704d6049c64b90ff0ce1205e15e868f888a0ffe4a1897b13ea281c7fa8a04816f02dc22e81c71f3209ac3474285801a239205bc2851a063fb40e380d3016e02d47cc83ff17ee140427c8325099e31521ffc817038e034c05a80b3050a340c7f68f990786111413389b3041a0c942308457177e012c0f086c50dd60bac3a583ff0271205e1428445064a115c0e380d3016a02cc6818fed1f320f0c13388170a6241b427b8c54902f08345df804b03c21b14375843f0e970bac4bf898512663fcc4bc4325838e0c92375c6c505b118fe11c8ca08ae707c41898ef51fba0cc2290c52d0b0111fe23f839689c3268c2b98a7c89573bd47ee80e90d890ffe40b85f51fa50e4e6d286fb191e0ffc03886b70ec6247a143c67d130a12ac7ef8978850b047409181c7056e0af4160820b04be034c1e18f81072614944798455050a2fdc12c856b099a140427c85090ad217b416e8049050e138434680130cfa1d2c52942858a4213840e38f991f020f0c13585a30ada40c431f8285004a3f0c262463f85b225ec3ea89eb13ea28244e682110dd60ecc73845a3887e25ea290c69d216d0e4e0e380d301663e6415e830d0b460e4c34e84b50c7a14821c9c5a3057a0c14186861d038e034c05a8f991f020e4c31d88030b9b09ac33843938b460af40e380d30166097c15b83930dde0cda1c9c1c701a602cc7cc83c30d8a06241c987bc8b470af4182830d038e034c7cc83c304be0b0415b85a30a49110e25d84428b47187408e812304d61a74479845509c20d2427b84f90b462fdc2e6452584d6071c7cc81b481130474044812487ab05f442b83d50cb6198c31f406b997e3a5c292806a90173f1403847d5929a3f3c41642ad860a0c6412f82ad113e1b145b285010662083233ec82510890c9613583248ccf087410f80190fd9188600e836c8be30bc44a344818faa2d4a1cac3950be10c967cc8670855b140c45d41b5912621ea001c5570005055e5618fbf04461884240413385d6261c4ba893312ee25e4425867d026606d4192880b0e2e0ab433381568d4b1f6c03886a50da621fc3838ee690ff311c405487191be15423d0c2391a3d08c677787a104611fa62958b5c8f431fa477740f981f21e844e046418cc61902425ce2b1d2624f46e847b185fe05c43d888568fff263439389908f9b0ec464047c9909633723c1c0a502e616522a3c57b0af2151c2cc47418f9a179a039c073129d1c366088291184617b431c407386fa115c15b82c104d20df422e87830e820ddc2d585a9041608241578b850b4a01ca1f8c3b303c901ce1f8870d0f92190c2f4831900e51f26222848b0dbe17ac04b807b06ce1ffa039c07306091e0e1be845d12451d5e0f283b300f50fc644a8c8f00660fc23a0c2c106fa11743a0837d088a09a415784a10e4e22048578a3a8e830df422e826913fa0f9446a43f191e20fc234dc8e90d350356052804301a9120e1c984828dbf25e439389848bd7235439388dc818b01f406243f1912a0ffc1f88da48bd30d9c3ec44ad87b60f9450a41318262080a177c371079d06be17781ae894f06e454f80cc89470f5c46c44a1894228842568a3a894312842538a2684af095c3ab42e791ce0f941734497810e21c21c1c6b50705123624684a30bd1124624885eb1476125c517459986361662001c22700050bbe25482ee8cf721fc47c418f9eca063a075c3fb01d5167617e906e86cb16741b245658cf641d212cc56504b107860f086de821b04341b545cd86321e0a2ccc68b0f9112c60e084b0821f0774087443983c21d021aac0430b990a06334843881d703ac14041af86aa06bc2cc482b85aa2522248c491144120a6859837a8f3f))) (q (ReplayFast.packedGroup 6 0x2b20e3c20b038d0c56105820505d714c400f42e58aae155474042db910e008426c42d78c8e05bc79b864085ab1a2c2d642c7837e0fba15ac3cd1eba0dc481a42ad8caa214a152c0570d4d0a7e01180130036438c2da428394060f6c46b426786920d2c27b861284a709bc129820c8323014c004415b85ca27aa064c1910192056a132c4d5060d098e33e85f6816f061c05b822283130624561881e8447088c49c82631276426c49a4263804e0f9c456422387c60f9449d826b1159085e544872714b907e611086c483c30f341e981a711e907360ef82c70446088405d84d4838f081400f4155a1661f94101415381a6257a0a8c36505910506674807718f904ce20c85dc82532ec4078c96104661642071c06d1f8a0e1206fc5690441034e259849b12b502e679f8fc1099902de05b815310e902de6e68d6102a23b7a05ac0b512661b7c2548984816b17c44fe40b394b20bc44ac40ad8b4e1c22034c0b501721fb44664053885a1e4a028c53903f100ae21a85410b6e17b2013c0b7001a00ac01380b301fa0c4c0f881a90cc6196c13580c7015a02445d28b11109a190c0288c9b0226014c10682c10246073403a80d30596211c5c8840100d21f6a069c3630895014e01581a9062607c401380b301fa02dc00680ad109a326c02886630cb62c44321831b0cd20c5c063853120da13ec069820b0672180c824805281a702cc01380ad04d602dc015865b01fa06a418981f1001a21347f780de80a70ae44c48052816f00ac059802702ee3e02059c0270056068c0598771012206a4336865b04d63fb44ff820b00f6414c1b88fef21fe06d2059c0ad005606a40d68317004e0f540488b9b100902b67c0802a813b058c3cb402b8056009c0e380ad013a02dc07f80fd01e202ca05bc027137a04ac05b8507174d0276056802b004e071c04e80ff01fa046407180b39f322dbc327409d838e00ac0138133013a02b404d8129023a024413582bd04be033c26a897b139a28244f58dbf13e902b601381c70166027405680d301fa03c2069c997016d02b601380b30136027405680fd113a153c3508123053e003442c40ad805602cc0139053013602740e380d30baa3a4405640d3823a009c059809d038e034c00686cd21761dba069c0b3106e009a059c027038e034c68180b3016a04cc4cb8314826700ac01382c1064a40ac85b41298baa3a442838620821b195c3fa40f1913a038e1aa86a1078d00ae01381c70056265c05b80ff01fa13f432781090a9e0a7a05bc027038e20e2015c1c7041200ac08c8b85016e009c07e80ff038e193c27f84ce8057009c0e3802b013a026c0718f5909fe15fc2ea86cd06e2326c5e340e38056033c013826b06fa117408e88370e4212c406fc0af036900ae68188f30a49009e01381ad038e034c01589cb13fd02de0678354804f009c01581c7025a340c43587f30255009e01380e320a602dc071802b1856009c0e380f1206a3ecc0a080de81e3038c0e380cf0fe5037e15e802b1856071c0948fb3020e21c43ea8414816f038c013905301c60b0415e8027016e1dec06f81190d99037e015830d21f2071c7488a7907fd02de15e80b71e56038406f86c4816f00ac15e830d21f20c1417182c11856071c13580c71d223ecc53c9085041215440c4881b09f61384078870d016e3be2071c10d038e00ac06983c31856097c0aa8d0301c6082c7cc802704d6168c87d8670821b00ac15e830d21f20c94013c02b06f60df415781c718560af41608531004e02440239057019e0a9412f8e9102520434081810705064274182826b018e01c409c86a50266085c0f0410d808e0af40158c2b038e04a481a8fb30212097c08686eb1ef6154210bc44913010786370898681c72fdc4f984cc804f00ac0e380d3206a0df40258101004e02cc05a81e10786340c12f8f990a620af41bd826b190e133c27b84f90f6e2fdc07186c5087e19547b480f883b738941cf8e2c834b050c1b64155a06a1544070850917ee21c205bcced1cce16fc4d0408b9b7210447584089811611fc0d2406ba15e262a015c0b7019e00ac5d287fd016e00ac04088a103b643fc035845708aa1732035c267011202dc015806b038e3f7477a80cf0283097c5b283ed0a1203a2044c0b7005602040ef806b08de01140e3812702123f7477a80cf038e0ab2035c0b7005602044508ba5019e04940aa806b056a098c10b878916c901ae13281c7016e033c0158ba5024a022408e825f2176082c0a0909d025e05240354265816e00ac5d280cf024a020445081550112076c5a54089816e00ac0678ba503b6011c08e81df038e097c85d8c9b0111076e05b802b019e071c0ed421781022284131832f06e606920edcc3b04be04365d2808116ca2a6c280810c82ab2e942fe85ff0ee60b5c37240f194b2290c4ac8a7314fd00ae01589cb016d00ae0158455016e033c133825f01e2050682b81c7128202441358b9b00f630ec0898c1104ca23c4101806a81e3071c4a082670056117c22e80b7019e03c47ee9053028201140f780a709f6020c25580e90faa0ae43ac4141838e049c0848fdd1282099c06782ad057208bc4bd40f1838e2504133802b08ba115405b80cf012209ac08e820b0412414c097807b0d9a01ac1328149061a19f4072839480d7071c13580c707de1a1464788951ede) (q (ReplayFast.packedGroup 6 0xef663083a7876207921b1c1e304662034606435f86e63ddc27a406f80ae01bc2f98fc50b0d0bee20e84d685f30ef41d340e380b2038a0f6c73d0d9a1e0a0f4ccf91ba20f3c6d1418f846a367a092cc670c7e32aa07ac027027203ec3cc40db8772000e00185311a3d000e00083b51b1a000c6c180a190ce3d640088013084d000e0018d07007a0ed46c6852303c600042b68405082211941fa82311f261b6436b86c10eb63de45e88f8e8007000c6ba8c7f00b236a2001c3b51b1a0004165804b099e219c6c18125000605ec6a380db0b620dc463f8d890066100c05083f308ca12fc88784c48143148c399872f0db61db407a81e88007351c2918d650c56000c6a085c11eca29041b88d8918fe028481081ec8007148c001412589fe13ec1da8d8d031e000207cc0f904d604920c7c0e11e922f9c0bd818f0b1a24aa174c611046109ee01e820706c641e207ac5751f1d00061cf80008143100c7c74001939e0d7c82989cf06be0ed478a80a10a3e03d45988de50002053476b862b008e14c48078e41007a08d427881e91e1a1b5c36a870b0eea0bec17c831f058609ec788837105d205cc3fd85a5219e2cf42ab8e8482e71cfc845405382e6014c39042e984d632a417483d9139109ee1af80a1082e26da07ac35f076a3c540138b988003273c1af851f01421084788841701ea031c135827b0a62390401e81e919c61b6436080010d6510864e7835f076a3c54050804718860d2c298900f098e1314720845109c611942028f0d08ea1e4c7e681a70d9a437a202c51f0b62104488f87330e5e1b6c3b685cf1f2503d61cf89cf0956273c023839f076a3c5407a822b046a2e6459e8e7481eb00f41cf89cf076a3c5420b80a10a3e07a436c86c10e761014786900f01ea437c2638fcd09b6108422744058db200f420240a1804e0282255c5311c8102861cf89cf076a3c542b680a117320432050c04705aa028481584aa8143011c05090db10fa1a347f7905286bf0ee43f541a38342068a1aac2fd06a9035617e80d4803b00741af42898cc60a220cec0270339158605e905084af017412b416d804e2cf20b0c561049d027e021809f02da0bf40b041bd837a009c48d45bd8cba1fba1d1c1e30745077e0ef8928835700340d541c18632204a088c1c102210d7e007835e851316f414445bf85fa1b2a2dac2c10e8d16461f383db14e90f8e1f283e311ae09ac5044583940e280c33883df0bbd08862b782208aff0b0430244978096160a1c8c397092e0e42282c3b1075e14122b4c963081210746804567881232522b1ce45081210746cd45559aca349c6388d1108e21cc22a7d091041915062b08ba11241149634684510f0d144e013894e845b347c708822d1fa5141e0df85b489fb14ac5c644e18d2e1c7a26ccf9d04dd135e20b88b28957028c86d887c894b011c59e44898a3a00cc02b8c1f0f021b4c1f389d488e3015c28e80330dc61be435a875d00da0f9c55843d7804e01ca0a8c26b004605421e7c0cb105d0c5e0d0819903010c2e182830b062e18e21e5cf8308720aaa1e0ce8f044e39421c5c6910f750d3e0bc864685fb0bf4192c02720b50bf617e831303e21e9482b801e85fb09ac5e4826b0cc6196c4518123069e190c82b80750336196c275826b06320c5c03988910cfe281a176d05700e50aee3168e9f0c523a8a12cc3c11062271212aca3704d62372100c13913ce0ac450041ef8402249a0eacfb30ee1065e57586270de60bb417989e8824b049446283d7118104961ed83e5135903b625685ea80530b0401440e99faa03b430f40298c0a117c0138461004600a407e813d06321d7c07f858d11fd00a622c845f08c204f418c81bf004e12241e781970052282c25e862519ea24441c684a514821dcc140818d0f3100a6013848903aa2904014845f032e06fc24481d503de12f4013846108b20f3c67a838b027a0c6409280e905763bd2092c027004613ec136876907960492074c31908be065c0df848903aa07bc25e8625004e118422c83cf19ea03a458983cb0ee626f20f7c13d060212e4487817f210609620eac19708b2117c230813d063206fc0ea84bd0d12187441a41d58912116409e81bf063211843d785030b1e0754013845f079e189488980e8832f009c0df846108be116424483cf027a0c640c08183165a0a7c56182fd0602065c0f7858f0f5e075462841ef804e06fc22c8461148207bc7b085010ace158c77a83d5064907be17f8909079a2d7c12a41979586065c0f783f504b107be4dc86230cbe3d841e6419795860c642c787af032e13dc28085af03de2d944dc859f07050f3e09e831907f6282c1e7829f07f23f3431287b92052140c3d78872879f0fec18c8849097a11c417083d104b21ebc003850117ee242212cc3cd04b20f3a254c24d0419122622f802708c223fa23fc20d00f2007a1f4cab707d224720d1c19f03461dda237c9511d2d10b62898d1a8833106411b82351a4d106672e82331a5d0dce2af83728427084c3a941d98b62076220ac8fb07b629c21f6c8fb07ca29ea1eac58f148205521e3c7d70e490f0e4858f58872b157430b4393a22229e21c2c2730b1d0e0e137832b04190dce295858086ab04841aa43658a3a135c565436387061b621aac02712290ce601380a4864b007c18dc02704dd02b601785170196) (ReplayFast.packedGroup 6 0x1b0c16a824d0c8e13ec27b853102ea06fc013802307fa051c12c83710a5e058c003836f0b1a02747ae820d07ea1c544978d7905d217e43e9425982ea009c011888d10f903a60ba8085897a06fc0428c870302061c7ee813d06560c1a042c531037e03a412c80fd01fe133c27b84f9039a04ec04280dd0c5e083425482f084b303a41fa834102ea12f40df80270302061c29781a103460bbc130887c81d30d040ba84bd037e03a412c81810a5e0dc4121425981d205d425e8531037e133c27b84f9120e3cec19983750c5e002408c8605041a0bc412e840b04b2183c3568ebc8817112c6bc40e982ea12f429881bf004e008c2058029027a16747e0818101fa03fc26780e9011e13ec004858d08be048c07c87d3046217d4475445f81fa05d407c8d792046202432e8fb50895102e0ba84bd037e009c011840b0302061407e80ff060e023c004858d004e09a443e440b82ea14c4013840b02c610fc4c283e51179102e0d0834102ea12f4298852f0f4e0b1c17783c5881603e21a0c175097a14c41a181bf004e0b2c1a58349022a40c4596829f002213e427d813d07fa0e5c3e1840b04b20d0202cc3c500b111262b9801e86370af418d421b804e0bfa0bac17508ba40ac22f90b682eb43140ba80ff01fa086c0b780bb004e13d484d84d8843705d427a83e1043605ec86243e18a620df210dc17502323e9427a8605034e03fc84d902b004e09bc10d8f5909f624ac2548139179e065c2fb421b86fa13d210cc0bb04dd05d60ba84f504360cac10c421ba0f605d688484f506fa13d484d8027025640d432b8ad311e6086c2528174843713d484d8027025640d432b8ad305821e9c137902b022606fc183821b008e14bc25b83f51eba0f8409c854d089228441ec8a2a8a3f1424187450d858242da27ad02b01f642da278c45f2221136e0df861880b32ee402c872a861f008c137830f15a50bee6f582fa89af3ea42b38c988817158c2b48229046e102a17dc2fb116610246f4440b9b623a342058e8680af015c29241ed80ae07b2029c05700a5037602b80dc82a3015c0a843c380ae0f0a269c0570add133602b853e858f015c16342db80ae0b6a05cc057017112ae02b88b683c3015c0f041a580ae069204ec0570139039602b80e488fb015c3d8447580ae17a2238c0570f59119602b88f481cf015c073444f80ae19120b7c05702dd110602b8658884f015c489442380ae22aa210c0570e41101602b859483bf015c0ef440180ae1f621f9c0570f6505ae02b816a8223015c08843f180ae1e3a1f7c05708f90b2602b82c88797015c31c43bd80ae1e6a1d3c05710690e9602b88028747015c41b438980ae1eba1bac0570ebd0d9e02b85e286c7015c3b9433380ae1982030c05700c10cc602b8748800f015c003414380ae050a0c9c05703250c9602b850c863b015c26942cf80ae0b3a18cc05709990c4e02b83ee8617015c1c442fd80ae0dd217cc05706cd0bc602b833084db015c136404980ae0122004c05700110b7e02b87948323015c0c8424d8582221211cc1992175088632e879c83cb015c0df86e8836f015c32a865d0cca0b7c48941a98352374c0db83b919f106de0f28dc9036e371c109c02703d3011c87641e583520e7c6e941b783520ec46e941a9991a06a467c9057035233e46e88dc70666146c0f2820b041236546d181d30a7212241d7839b08e2373c6e487310abe090483f89251b9636b40db85b1042507966da8dc7006a06a467c8dd1075e0e6c6e78dc90abe41fc6e585f50b6210347b141a9835207942988d9483cb06a46e8851d0122032c0f28dad04520c744478b570da60dcc6d18f4b0b4a082427785f51b6907960d4802f0122223c3f4856b0b4a09340f441ad879642ca0d4c3b31b8d066e0138424829725ec4fa82f1128504ce02b8220824f21b440883a305f2052a03dc8a51186088a03ac0011ca1015e03a8057069601ea03ac07500f6015c336865b206216b203ac07b008e3e0482d406d8a4e09ea02bc3bd00ae415c03d405786260c2c7c0805720b61694597806d161a00cc3fc406d80da082c093406d9f022f2202bcf8120b63e045e481270616032c017831300ae01b43588f5700f63e045e4852b0b4a04cc0d486690416066c03a81ad1eb2004427a84410c02111a0d6c0cb005e0c4c0d687f103c906b61d08b8083370c2c03d83130cda06b41b883d305fa08e4384851d16fa108c5c0412780f606a40cd8c87024d0c2e7c08bc900f60c2c5678f8106e201d45818ba115c6416c2d283190ec61b6c18e8b1f15b50c7628e822917d10c661898ab109de14742fc8adb04162b9a185cacf035a19b41e983a115e60bf41dc8b0485fb01ec29590dd09e908e659781e58742310a099c65b03363f8a03dc36300f6024419283a5047207940d483190cda066c334831d21aa2b6c57283a7160a150418590a315c605ec313822902662bfa03dc325074a01ec17e8ace877b009c5e443a5864a0c4c5c883f1169e100211cc239064a2e841d2831307e2100403d82fd165e2c7458a822709110e960f2836305fa0ecc5674363864a1d5a11cc239064b071c1924239874a0ef4048823906c62e4a11cc239046e2dda1dec40100f60bf458e823516650e9618983bd0a72079419983f113ae100403d80410f020bf43688b19166616cc1d284671649)))) (q (q (ReplayFast.packedGroup 6 0x40ac04d807f007a00c4655839f1949026e0d480c70002169c1cf8d991926026c6ef40c79bce36846fc8c9d018e378203fc04700fd031e0848b96813708d41b2407f829a3d8403f809b115210445f681da81373de435d8f570136390c7288cab172e38ea04dc41117d901fe04d8b3d00fe031c7238edd02ae3a1c0fb86e6818f00042d380c70c56074a063c91d156e0f6c5af8a988137031c135809b019e169c00040cf819e074e1cf8ed2819f18ac4e48235073e38f204dce471e0a3c947ff8cea80ff2cf404d8f0f1c8e3b747828f2519d63a1c2ac81d31ffe1b9c1f3807e8137033c368875d0eca000417285a7013614dc2a485c70aee0e7c3ed8c471c79055e7878f051e4a2e5c67540cf80020b942d3809b066a14dc06784670ea6074c70540cf8b8a170c4988ac907b62d7c551409b873e3c0203fc6d31e961b6c19a85370a92170c3674053941e0f645114017804e005c0238053034e07b2029c1e9002e0ce48078053096e415c82982ef0d7a167c43e4017a0a601fc02381151e5a415c27d84ff013607a417f90e308d6005c8148fcd0b3e114443e409b827e033c068809b03222384437848280ff011c6d980a5014e30ec4b380cf01a201fc24380170b7606420a9c3a302e21012069c0d3093a054a069c0d3150d04561b8905306e2055c1658079022a40c46c28e471e4a43c4675415786e210a4133408d811a055c1fa42cb86e201e48298349069604541658f2909ee003c1b6842905d60ee468c42eb85d60bf41dc8c7885fb169c1dc8c470da61fe47a58d2b09de17d41048d5085d70ee46c1426384c604e216dccf5086a1d9a153d111129e43e4849422b9b5e36741158df682230a9c1494069822233dc16d8db720ae0b6c0348db68223322c6e180cb05b636dc4cb83b91b8a0bac6c9820d05fa19ac6dc810f074236ea087c5450a56157c087811104ee42ca17ec2db1b6e0ee46e285a507420dcc6dd42eb85b636dc1dc804d1b890b6e1a182db05d636ac1d98cf706862d6c00f839b075e0ce40898dbb0e523702175c3b319ee0bac6c982fd0456089c6e28db521d60ebc6e042fd85d60ecc67b82fd0762371217ecd9306860e6c1d78dbb1b82157c83f86fb167d0bae1d98cf7008a0ec41cd8dc51b7614b411242db9b8a0ec46db41ef804e008c27b850103dd01a66e285311916370c2d38d93077233dc02382db1b720834034839f1b750b6e1b2866b0456031c59e8daa858f16ac0bf425f814a1094186882d18e235946b085a5068a356c03c8d11040e0b2c0d4403b807600d40208c66822314ac1b983950325043e130837280d3011c04180650a8a07744b380a3022214ec068806904be043a14cc5191f95016e14c90410a722ac402d8f5506ad0b1623d82da855b15e42bd8876853f144418e427b8a3209ea103c5f3007a081c83586d709e61d6c1ac429d84c21122098c2c506c604c410640c585d6083202ec05d01890a266408c67046a31c2136c033149108861358023060e08844dc4251807a094212ed05908c5094610386d90d821b4439781d7223e127c7bc41fd83fa0e1a04fc11b02420bf40118355013e01741c7424d8fc21f7205bc683016d091610682610261090e0138a388223033c08841f9a0ae321c0c341f584a230ca0e6c1bf09a607320d2c3690559060607f81e482d7042c0f240ed82ee0d3a027c26b09fa01cc2af85af169a0ddc1be801f00ca16ac0c0804f08f203b40c984771fde12f2076c01f085e1e442f683c901da00240b584e3098d0606130838a809f09ac01184fd00e60ddc00f806504d2060427e855f06fa0ddc2c2852d0b5e31541e4804f06ea3cec186404f809e141c186418184d613f41bb8073003e16a45a682690b560df405290b117b605c40b383c9001210cc3b3830682ff16a42bd826b0046157c1e585110c660ef4238863d04d209840bf856b030211d485981a50f72238418241a58abe09ac1cb801100323d640d28073003d06061e5863d0abe06042db85e707a606847b68906830309ac011855f0af618cc31e8471079605fc1308269077a0e443a0856107a606840cc8f6d089e0fcc14f81f882ff14441de826d0b720fec12284850721050e01390e6821307dc62341058cba0a2415440ed85460a7400f40e990d2261c2ba8a3e81cb33241dc8c6e800f14c40ba802701d2001c07282cb069240c427c80ed0c7623fc7a6879881db06fc0bf90070f86168a072c00701d214c40ba802701ca03f407f8c8702f6043401182d510fa24bc2c68f5d0e5210fa072c007037e039422b8371020a20f40bf824305de166c1578445091605d401382bd01d904162228007091603a40ba81bf004e0b8c18183010c7a18ec4a08105067e3d347ef84af07b62852072c0e9000e14c401387a71f66139c3b8810b021218f431a863b01ca13ec1bd871f03ea10044458c97070503960748fb30ee2001c7ac8011060206fc81a84e70216039431d86350c7a0c0c08487a7062604ac013802306f61c7c0a18833081e0ad4394851f072d001e12680e90a6205d40df800705960d2c1a49031165a004427c84fb0d86068409e83970f860ff47ae83c4800f03a40ba81bf004e001c0258181030e14bc3d38fdd03420c0c22282c7055e135c2b480cb091e17aa12cc59f0d5d001e003824d837e009c07e829e800f03a47ac852b1fc2) (q (ReplayFast.packedGroup 6 0x2ec16782d6811f0f841068177008a023c356417784c220a2047c1bf025a03fc013826f0952023c0bb85130fc5023e01380231af2023c1b9837c815f03f407f80270046163405781e4817f009c01180bf070d074e0df8027004603fc09d84cb027e058c07e817507f21164214813511060f4c09b90b6806f00dc68e81d71b0107263438678838f1024128409f804e027a0d1c1a7047102261f880888043004401041958602210a020c04104d900760ca81a28037006c00e41c5856e07ba0e1c1370ea901c6171807082cf059c23e405788b6015a0e0c171099906ce22885bc819306cc064400d801a1e7a073c0e705bd027608f809c816b16ac2d482f907fa02d41f941b7836e37d46ee84071bd906de65a841b16cd02d623980998856064a04ac0b5012a026445e419d86f604d20c7c3cf1a2105e63fc8d26824b14ac3e381930b5616a41348261024a11c448041258a8614ac3e38be51eb2003c10182a11371031e0408c64812f0a2409282370466335a010c0210102185202dc5a504aa025c2b685a90b5609a44fe81b900b628ec2b282f30e22276c3768a2f047a083c256826113a208440bc89ef079a1ee467a82db07f5016e13485ab0b5215b42bd857904c2169412a89fd0372025c40a89d10156192c51089ef0c3a0a341de87ab0ba21444514844b13ca04e449f80c70cde172438983db0e6e1c0402d41838c3a1eac0e0417986fe169412a80970c4e15b405581b90c9618344f78a2f140e013c304417390a2218442f41578cba1ea421382a8807700ec5608ca3005e344a01bc037007a00e468240379a3a00dc6ce41538abe16141638580829f0ebc66341358f322d7c47f406b80d625fa090cfd3045a089c1198d40822f21cc21f40518bee181409c400b8dee1be414784c900160142087c899021e226c728410f846a1e82084c1a9031e37e207bc41704f503b62fa8bba81d3252c28640b3865626e204ac095012e088a02ac63d001a07bc01580550c7a0724013863716ba160413781fb064a142c7f381a1036e193202ac63d0392009c2bd852d103100ae2d4859880130024015860500aa02cc0138425014a0b4c48183e7151d00ae004848b088a00ac81581c30166172c10b402b805602ce0048512805740c4015800910aa02cc19c857c816718f47d2858b0abe3d8423c83f50ec100ae004802b00ab009c8158009129e1e62015c027129e1092004c63d001a18c4135857b055a15e40c984bb00aa002481580d1008a00240e1902b00aa09ac24584450dbe025c2f5400980aa02cc2bc857b0c7a0034318819309760ab431b802b04d6002402282a701a3111c04b860e801316a413580d1190e1e2c7f7811b024212fc1bb83a52226446c23c800881a301a405a814f1d36104403d40b5915e088a015c0b30af215ec31e800d0c62064c25d82770b520ab431b802b07860dda02ac26b0c7a01540528d4901a211140598637091607247f785eb07ca02d202ac0d1088a15e42bd863d001a18c40c984bb0b5218dc24586272056070c25c842301d235440768d0f00aa22040038d4a81db01340e340e98af215ec31e800d0c62064c25d86370b5212e421181c320561114135848b002e228c37d888081a302cc2bc857b0c7a0034318819309760ab402282a7089502ce2bc857b0c7a0034318819309760ab40598393008902ce2bc857b0c7a00343188193097616a4156826b0c6e40c406880e9014a109405940e9a056118a059cd491a963544206846320563e9405989a281a30be42118afb1506118a067c1bd067a2552022ccc51d7e011476083b91aa6033c1cf8eb4808b011472c80d101d20df41bd885d03ba043a074c0d11aa6032c01780451cb2081470d80e91cda184425480271d6a22fc02c88271d661a7c3da40e99aa6032c1d982291d52217407b88be81a3011472c8437040a03445a38ea910c60ebc2af822521623af42c28581001e11dc34585a90f9e0912068d05706f9011602280d106fe10dc796886281a303a456a404583e2083475a843701a20114074cd53076614c47544045808a0892068ceb51d8202b46a980cf842625c2063c6810bf61de438c827881472aa409a88648137010443c403f807e00f45cf407f94ae0f6c477406786e63eb41e640538bfe0cb200bc531018e005c82981151e5a415c27c8f610672014c03f80ed08ba019a03fc24f0339019e24881770c92019c13581170369019e19f8b5f01f1014e19c80171e5a13ec0638047019e014c1fe8021003612c40514053802e3cb427c8f6120a6031c19c80cf0e5a0bbc82b86471fae13fc023811501a2060c29d8067065203a408a9053018e415c7968515002e13e47b08339019e1cb4177864708b619dc04d80531f5200c403f40d18c8e03440e28b3d01d3124432480f8819f0ce400b8f2d09f23d8427d80c720a6011c08a816702e2054c0d3819105de3cb427c8f610a2a415c02381090ac6135c067855b081240ac33b80e9083a37ba067c03321721b443698f571e96033c1cf800115c23c0a084c14d1ec205b450f897f141e042411583811c7e2fb47854109943e123c24d902b144d033e78b8f07172e3c9a063c01720a6031c22e84be818f005c79684f91ec2415c08a817d018e12f43fb810d079a06d2063c17d02f2005c79684f91ec2145480790570a62414c08a845b02e6) (ReplayFast.packedGroup 6 0x2be09d8027026e02bc43e41518052125a057c35b015d04fe01489ca8277009c3cc8137826e044c09d858b004e14ac15e902b0d1a13ec884845502460fdc052809502d21a1209dc1130c7a421a09bc027022640ac5ae8c11052204ec1058209027e0f5c15e826f061e09040d08137050a253209fd03108ba0a9a09dc11305222d74346863d0d3a1dac2758199061d04de05284250aa904ce2958584825b0e841db8e83045238fa094c60909260b62093c0290b35047e2bd8579053d023e047837a823300a43d3405f85a20c1a01dc05f007604642d585a9023e049c10481750582118c0a8850c824f06fc81a80e9223a44041e9838905020e9c27b85af063a1f1c7eb411f807605d42c14119807605d40df819f034204fc23291010b0500ee2869031004e029434582690b4a052c212820b041200ec0bf87850f79017e093857b069a26cc091811f004e00a408c85bf04d21e2c104814b004e109434591110b4a008c2d4803b0c7a0c14319817f203a0d9c0f0805e807700ec6388d111aca356c69385291039049e0918027005209a412f40f3863203cc099410186a20f5a07fc6991e9903f60ba80a481eb0aac81986550bc20972074c02909cd03866b183a11da9037e22b83fa8007000c6c840bf81c200a408040bb8f9a31ca05cc9b50172270407d89c70176171c4e440bb817227043468fef134d02e601388c6816712b425140af80ce0dda04fca1902e50276014908e811f005c1bb4085804e225a039c51910390186014852e808b14040f9402981fa03fc0ba802700520abc1608119057a0114030848b162205bc05d8085011e0d444d9807311e200ec04e81290242082413781d10b4a207204ec8470dbd021607e80ff00520464030816f017606fc26980df0109023e01482bd01fa03fc08c806102de02ec013826f00461634588804502ea167c042808701f101860228029057a046416080fd01fe06fc01380d51f823cd40c2813b011e076c1058261013a01840cb806b087e07347df84f9099e120204ecb41022604dc12d408f837e01140138029023203540c2813f02763cd409182c10172023c0fc86a913660274093806a813b05d4121910100bd023e02281bf004e00a408c80d501720b04043864700d5021e105843e810b01140148119056e048c07e80ff037e073418c8509027a154416e40618c8e01160ba802902460af40bd8027004603f407f809d0b1a058c0df804500be04640ef80bb056e321c7ac84fb0aa20184137859f1371018612c824280bf0df42c14045805205ec07e80ff013a02ec02f80e9008a021c01380230b1a0af415b831b0ad6167c40480b30a1206241cc405f804e008c014809d008a03f407f858d017605ec121882104b10116014812302ea009c0ce4029804e00a41348175067d00a6022805f08c217bc07a8061008a017c22c8461005203f407f8175004e008c348830b1de2021427b85010ed102162c190f507aa153a030c04500be11842f7817501ea165c2c1405f8afe01160308085011e017c09c804502d6027c85789f6813f11140ba809f09421c9a04fc0fd01fe009c01182b1013e163409690af07be283a04fc11b088a03fc0ba81bf004e008c1ba81e5036204fc0ff89dd09220a2a022c17500c2017c08d8445010a03f407f8027004628ec50081770b1a01140f281ff0401017e02f81bf0c320dec04f408f82ea06fc04780bf0c3202ba05fc0bf02c905ae8578175144105960308a0100c205d451d816500c205d40df816b088a113430c83be82d70184047802702ee011602f804500c203f407f8175004e008c2c68375027e3ddc1f48727091a0cea0b2c06102ea009c49883e5158d023e042806101fa03fc0ba80270046023c0ff816b0b1a05940c0ca3b02ef286c1ef88e282cb023c79e80bf80c205d405f90af144102fe0ba8027039202fc096d0af11b502fe22281bb215e18ac31484df0ea21c647c689f6811f018449b90af0401021602f8061037e0834042809f062a03f407f802704de14c405d80bf06f2067c1ba405f80c206fc02f8085932642da02fc17500be0214047811b015f112c022408580be027c03080ff041a153c18a808502360f82042c0fd01fe05d40df8027025a02bc10c82cf02de0aec1ee405f813e021408d8165038a023c0578fe720660dbc2f2805f1255023e07e80ff004e008c032808f1fed0596042811b02ca076c859416582ea009c04f808506e2046c057801f10f9021603080ff037e009c0119023099624dc0b280850a620832042c1751fee42cc1e88083071a02120b2c37d013f05d42318a792046027a047c58d03010186013802300c2042c0b281ff011e06020b2c0ff0a9e0694819408f804e008c07e80ff0b1a02ec03081c504ae09bc487868b005603f40d2903f0616216c086406181fa03fc0df8027011e075c08d8061041a153c18a817680c305d4231811b03b642cc03081a102ca058c26881d31f150186859811b037e009c011837500c20bc41c784f70a02140c0438443119e3f520ebc08f02ea06fc30c8a79013f0ae4022408f811e05d40df89930895023e0df8175004e023c08d81d7041a027c0ed826f216607b42bd84cf06ed07b6137868b032a3d3418c81dd02f609620eec43f01f1076e013802303f9075e047811b037e03f407f8027062a08142a7817784de))) (q (q (ReplayFast.packedGroup 6 0xecc162895321de01da024c007008a0dc400f82612166165c7d0820504d2016c468826b009204c415082a30116013c1e4812900f6065c09c846f07660ebc4a990ef014a108410a408ba20206841708197137204e4237839b0eb217d476b407b80b601141b88007009e04a40cb813900f21b742374079922e385a02dc045000e045403c8597003e1f3c02d4079808a0454003801f008a15ec3c8874503250116003808b013201142d4857b00f609ac01180a8808b01ec05180af011601e413588ed06fa161427e804522021c6c643883c815f022c003809900f602bc2d7826b014a16a41538079004616ac476837d04d22f941ca84fd220206840d590430fa2130c0d780e0815f01ec13585a9004615ec05180a991a20d742cc80a90d16001c18a82448147022c00380999fee0312045c07b04d6008c1b0808b0b520b22045c00708d201e4045826904c5022e00384da80f701ec003847e80f7098403c90c1092a0e147d0853c80f3022c04c807904c2022c003807b04190266130808b000e007c03dc58f00f61252045c37d000e03141358023024901ee21a80072182165c1e5826909b60c3202fd0c10b2e09a4130804900be0e1202dc2612165015e2a280070b5216ac13081ac80271f441848704801b003408980570f3100361b9811300ae14ac003887d18460a447ac85311eba004c006819911ee094a02bc52b000e1a3481882a718460a442c08c110a62157402b800d08720832015c2731fed0036007800d004e0a9c19f400d804e008c0068007001e0a9c2d4805b06f60d7410682610056055202dc02701f202cc02d400d822640c4003852b0b56003c1bd8605041a1514134826104e62004110805104c600340cb4077908206a2034c67d027a065a033c3fd05f50156000815e809b0a4c0888294805b11442704015804e114a008c43b0bf2043a002c00503d5003e0038017022a003c00a8351009a00b404c8067002201541d0807719c100560078c87022a005c00385311e5200541db806798ce31bc63f80ed18e9005600b852b1eb2003c04c8140801f14c40078c87022a005c00a806900ce0edc0518e4c80cf005c08a8c87001e005403380699e52347c68a86f50531019e00b800f002a14ac7ac8011190e0e8402a8e41013202ba02ac027014213f43548a93012900560038d0f076e0e8470e8e19001213f2007c09900ce321c08a80170a563d6400a801103c6001c1068b5500d203240078121024a43a2007c52b1eb2003c81880550266044c2d7855d04c2080c0f3877e80ab009c0038055117a19ec1ed897c80d3001c2958f59002219341af40678132321c08a8017000e40c401380690b4a019c01385a508ba21f2034c51d0066034406c80691d62022c6a68bed029a01ea06cc03303d61b4c7a585f509dd034661a8b6d0eba0f6c27440998a563d64009801501a203645a685af1f9a0e5404c40d981a214ac7ac801500261a2c2bc85a909560fcc30d83bc81a340c42958f5900260a4422b8fcc819303246c68df51d161d3c79040c981920eac6c181c71a0d03266f281c71e1902be71e80d91b31028e00b8d1d005e045471c85190bea032c0714093834206641888484807f00fc6cb406d99ca1f2201dc0af01f601b401d8a6280db028c06889650966028c013891901721afc38886ed0e2e1b1c55a80d112ca0bdc33a809302ba0324616806d047d028e55b80af01722ad401d8a630d02421c0688965004e246424584b5014503460ba80ae80e300a40ea403b804e246401d8070815f009c48c807187ca2aba01dd09914f900de01489bc800f02bc00383d70075001e038852b17ca01c4057826b000e029410580f712963ca401b820904d21694160867d01a201ac078812103a21fe40c74071841202bc135802301ee04041b885a90a8e15e41a8801116b2001c0528037041616ac009802d04d2169434d809500e20342080c11f020202bc2bc835100222d64295826b004608242d580f70b52110401b8007014a082c153844b101d047e0578579006e03dc29582090b5216ac1358023023e1f041b881c2820302bc134826b000e15e41a8801116b214ac01182090b5603dc2d48441006e09ac011909b0306183c3a5403781ee02bc2d485ab025a00dc080817f21360ad407c4037815e098401b86ef00220d4201bc037025b252c07b403786a202bc1358007014a082c79480f70a5608242d485ab0046169400981530202189c2bc84410c7a0fcc0968569026e0e7401b41379a5235f43fc8d16820302bc00385da81ef00ec05740d19a2205e46b24007815e00ec2958209015e16a42d5820b04d6008c2d2813b205615e422082ed0202004400983f315261aa4068837116be001c28740d1899e008c3e08f2920561c540b180f7085a034409b4163921a03442f98c7e81ef149c5498627029a058c07b8df315ee3c7207bc7f901ee0e846964163a05603442f98d07000e01b207bce651bfe03dc6d3413b827602bc2d7852b04d6008c1ca85ab0b520cc45a684fd02c60dec0d98363056e17b20b1c13b015e16bc295826b00460e542d585a9066213f41b884ed02021dfc009843507e504ee057826b05da02bc4a58269030e222418b8264826f380465383cf1c9102be057813b07ae009c2958023026e0a446088fad10fa2d741ca80670fbe0cbc15f82b30801) (ReplayFast.packedGroup 6 0x1be01388e280b7009c4654059804e2322028c02711b1011601388b88047009c011403d80de00340088d62806b0064504400b806a335c01e800b0a62328201ac0270126332c007800b19420e6c290855f199d002e01a800b0116011466b839f04c215ac6674045804e003401a800b0116335c2d381e30172129404b403d8762332a01ac0350017332c00583b119ad002e0038cbf07660ebc1cd8c7119aa333c869800a806b00d40458cd6806b078c3f3800d076a0ee41cf8cd518e2333c050801719a2334c2d884030ae232fc006800719ae0ec466583b5073e005c66a8ccf19a6020c1038143035100461dc808b0a3a335c0658bb70116335c06580390122078c00883711da2016408b8ed8802302440f1808b007a1adc3b186b10df210fc0138cd701960dec03c8045041a0044254803504de1df485940458122078c01c8209083202cc3988241063500f604590f319ad002e0d482af00a200f400681eb0dae1d6c368851d008a17d40ec8cd108520fec65c85930016107c65684991995011600680ed199900d62d284ef014500c6351803102fa003c3fb4031801e096200cc3150027098400c8031014a0b8c0ba804504d6025418f801301521c5c3a6805b0d16281c03f803503721b241f640358c4e00d2052c26b012a240c0ba83e5151500c600c826b008a0c7c007830d0d163d341414019808a0c7c00780191312052c4bd819502b5006600c8095008a0c7c009800f0b4a003405280ad045e04fc10487db03520934018881d015f147405740b3801e169438487f1015f145c71640ad84d60254022831f002602a438886ed014a003400c8091041e08f411d85170bbe083c1358095008a0c7c00980a90e1e1bc438b86b9001a02442d281b9139a02ac06680ad048d02a641f83210372240a052c01901220254022831f002609ac45f89a912e606e4340866f01561c3c25386f1001e00342d280a51c5a00bc1d88e20814b147456584890da6092c7a585350a95006600785a3008a0c7c2b580190296029405483a9001a14742d2820918e2349c056c03310390296022831f02960254009826b084a352200cc0a5003102a6007802f150102960ba813d0ad6160c88080c1017a201a00cc00f04d615ac0fa821f043a035c2d6850100320dac34b813480ff24141f28a8c808b09a413588ef008a09a4135800f21b201fa04ac69109e2016a044c00f04e901ee180864680f335841dc8ee280df38a401783af1c4100be03c806f001a145c0178e27194219442d3807b1c2e202c868407b801a01bc6888ca1015a01ea037c06f005e389c71484dd001a169c2b68647082618a401d84e5156501be598800d005e389c65081a900a201bc03dc2091bf900be01780171a2101e60458e2c805f04540458091194219440068e23005e38b428b90cc801b01ec01380a300f23b9c0068ecd012a38ac04490ef07363b5a044c60b035101ee03c807b1dcd01e6044807904260002051c00f1dce01e4013800f1dce026606d81e90001025629880791dce14b40078ecd073616042af8ed68127003c006408b801e009c00640898772359203dcd65001e009c00683b31d9901e61d88ecc80ef003c16a4065801e073a02fc00f0b3d016e0078f4d0b05015e0078f4c809f008c2439029174501260078112806b012448140138bbe004c01a80448027004c86c826b006a01fa022c3e514b500d601a803787c6281a01ac027006a01144814035857200d401b8027009324142e388fa806f05d41578037009205d40e5810b0916034c82c904b218a03d432a86570b2211542c782a907a60fec049403787ce0f6c4ae803712ad01260ba882d03721a040ba8027055e0c9c38b86c7084a0574077892c808b0f9c1ed8a8f14ee00de00990d8806b00d4815868d004e416448188b5096a1a0447e846d117d00d6815868d006a416425a83e719222574542846d017100d634680131e9a0f6c501400f802601141bd800f06ed004e01a8583008a16a41e98013000e21aa01ac5ab2212004e003803704d21a5c022826b20b205d407d819b014a00d45af85a9009212d45a6882d009e0c240098d490e8629da024c0370d2e41640ba84c50c7a18c400380090af215ec007804504d600d45af8415014a008c0cd8455039603ec13485a908461eac0b4884f0236098418a843d01e634ea01ac03500921c9201ac0370d2e4164022887304d605d4052800f033609a42d284b5105a0c3401a8d5c809f1a5c80e81490ece33d4271842b032202d40b080ea806b18244a68d6518e2356c01a851b01a101260228597078e2d7a01bc049008a160c2cb83d3034e001c01b4049888a09a41ff404580b6013c0038045009216bc1b8801f00ca3152027c049008a001c860804e809301140038049009f007c14d820c80930114024858f085e016c00382610b5609a402b8193216614ac0c6805f009e15145d3826b0272068c08281bf014a19f404a8952809f15145d3859704d6055c06a804f005219f4212818a809f15142c7842f0b2e318c0448374809316ac003804506e2007c134805b088a09ac13082051f420124052909b061a027c2638811050d012600380492202069c01b40498b2e016c024865d000e01140c68371003e013c2ae865d040a09a402d826b000e04e403b81970ece3d8409340778cba001c23780790dba)) (q (ReplayFast.packedGroup 6 0xf9c002800700de01e42f790ae800f1a347f780068003000401d400780020292002c0010145000e51f800184d2006484d8315003200241be8005000602240038119028e0c3400580c70cfa0c54000800f0b4a02bc017803300222074693820902a204aa005c315000600640038119061a0ce40058315001e0772003c315003200241bd837d000a002c001805f011200040078ff7018a0fac0068013000e03a40388063020e0082003c67d061a02bc017800700220a9469340138032002c004837b06fa0ce4074806309ee3cb2006c019001600241bd8ff706fa098433380d1001a031c04080470045003604483eb00120c5400c837d000609840068071004a06bc33e84c10079003618a801900160984004837b01a203141608005000600042d2801d061a03740748f2900c6146429987c5103a032c8508d2c8013006423083150032426c005800301b242bc01f40058012004c00c800b001e001404b80f8800b002400980190016000c0078307058603e40ac82cd001e098400580f902b215ac007800d0002003c28c800516c1003665e8cbb075a31b2004c00d008e05b400980190016003c00487db01f1002602f80030032002c13089b9060e010c00a827f01890016000800f0b4a001401c83b903d61fe43698caf1e9600ac61a8cde800b16cc002876309de2ac42fa8c6904120022002c6fd0db6001413e4013a1360062006c01921360064005800f001a005c00d80c501f2004c3ed401b80320df40058052802f003c130856b00d9003600780408007169401a868b00ae007c03b860700ee16243458057001e098484d80a1010a02543408003041e30cc026801b021a0b8c193870f0de202c412480ab00a1000e0188001001e17d42f987d31af208240918f290089000600c80010006003410d800b001e03e4016808e801b00341be8018801b000c00083390032002c00b84ed01f1000e0018001002a003418a800f004e011c0b687070781009e0018001002a003418a800f004e3bfc11a8e34804f000418a800f0672000c01480150032042400580270c163942013c00d062a003c38382351eca01d200fd09b01f1000600c800b001e007c02a8f650001007e0078001004e006400580f9003e19da013c0190016003c0138d9107423c647b280550446013c0604027804e1aaa00fc697009612dc04483ee8007169401a800b018a000c19c804902323fda001c01f2136002c0078003062a0ee407c83a105d23c6200fc00f0d56016400f800b001e0df410d804905ea09847fb802d00ba10c405480b3084206da02cc00f06721aaa02ac00f062a08c2000c0550002154c001405388ae2efa024c5a5011e00d2004c0091982022c664839f01ca084c661400980a633240a780090091014e1a183b11981013e029804f21360f9c05c4053809e3fbc346869300b6171c02c404f815a002c07c4007800e021a026c00f0329012e00790d88013001c004404381920ce201fc0a90016024a010c5031011006e04881bd007e033a005c01b0016115c032401b801e1762005d09b0036003c2cb82750b3e03fc005812b0c9a3f747bb910d06e2007c14e81bf098e098418a8155025e0c3481f867d01be06a424281af1d963e8c76d400b8086003c07f909b0036169415b8261062a0824025812f009a0084005819700d2009425e809c8043169400d800f01fe04bc0268377023a0c1c26a83c9002a35fa005c02100150136010830d0cfa002e006800b0352207472d860b1bf9012e1048315001e098400d90f70b2e0ad4109856b1e5201ac022c00f0b4a056411880730099010e157800f0b2e16b433980ff0b3e010c84d801b21ee40d41be837b2202082c1098353056e09842b58d79009603a403080710206122c17189b90ffe011413885d7052e1c0c37f87390e1e4104191899e8097003c18684c7016d011602c83e51385010e84d800f21ee112a00dc0570d161a5c00785970052010c02985970036015c34b868b009e012c0078699008a010c0148653013e14c401e80d7019a02fc16e404b801e015c34b868b008600a42cb804f0096014e86d80a6809f00a4263404b801e0cda021c0290086012c1dd404580ae1a6434580290619010602080bb07723372020c3b3017500fe0dc80448043026c020803e802b004c1048339000e05f400a807b065601fc81581b4802b0ce40ba80210026014c009801506560ce40be8171036a168405e80c307a2039c0464021809e0df4009801504120cac19c817d008e03540b68021017a195c53681b4809f004c06988548027001c2cf833902fa05c482580290026005c06a821300fa44040238213009e020c79680a909f6019a009c013011e0ce40be8261000e0df405a80990a0902d6105833902fa001c05a8e37076a38ca05ac5a504120ce40be8029000e010405a83b51cc61fe477f40b59cc21fe477d4099823a02d2009c20b0025009e013809881b3009c0c0404f804e013a06bc02705cd0356013871a81a7009c07e40c7804e031a067c027019d0176013805c8047008c38e40d1804e234a066c0230289032601381c08183009c46140bd804e1f7a05ac02702cd02ce01380d4815b009c49740a9804e143a052c0270f19028e013833e8143009c4114095804e23aa049c027068d0246013833c8107009c871407f804e40ba03cc02711b5) (ReplayFast.packedGroup 1 0x140058005000e002400185c7000100260068037001216d409c400d8012002e07d81388013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25181 : (runProg 6 (evenMask 217) (s25181,get4 s25181 0) p25181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h58 h68 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4344 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R (R Z5541 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2138,Z6496,Z2138,Z2138⟩,⟨(R (R Z3118 u116 116) u122 122),Z7183,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4654 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,(R Z5775 u36 36),Z1280,Z1280⟩,⟨Z2342,(R Z6729 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3271 63),Z7462,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4865 u36 36),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1536,(R Z6016 u68 68),Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6895,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,Z7770,Z3575,Z3575⟩⟩,⟨⟨Z719,(R (R (R Z5334 u26 26) u86 86) u90 90),Z719,Z719⟩,⟨(R u38 Z1873 38),Z6202,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7023,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4418 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5568 u26 26) u90 90) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,(R Z6558 u116 116),Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7238,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4712,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1382,Z5836,Z1382,Z1382⟩,⟨(R u38 Z2359 38),(R Z6753 u68 68),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3318,(R Z7640 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z604 76),Z4892,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1627 u24 24),Z6064,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6915,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R Z7837 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z748 79),(R Z5369 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6250,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2852 127),Z7051,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4502,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5586 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2240,Z6616,Z2240,Z2240⟩,⟨(R Z3225 u122 122),(R Z7269 u116 116),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4791 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5868,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2397 u106 106),(R Z6819 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3418,Z7680,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5104 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6943 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739⟩,⟨⟨(R u79 Z786 79),(R Z5412 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1944 38),Z6306,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2961 u122 122),Z7114,(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4572 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5728,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u76 Z2288 76),(R Z6702 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3255 127),Z7358,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4824 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R Z5968 u68 68),Z1499,Z1499⟩,⟨Z2492,(R Z6857 u68 68),Z2492,Z2492⟩,⟨Z3503,(R Z7724 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z702,(R Z5173 u106 106),Z702,Z702⟩,⟨Z1799,(R Z6158 u116 116),Z1799,Z1799⟩,⟨(R u113 Z2733 113),Z6987,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5511 u26 26) u36 36) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2040 40),Z6430,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),Z7143,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4258 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4374 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z5548 u26 26) u36 36) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u58 Z2142 58),Z6518,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7192,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4665 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z5783 u36 36),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R Z6735 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z7481,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4878,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1550 u86 86),Z6030,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z6899,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,(R Z7794 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z723,(R (R (R Z5338 u26 26) u86 86) u90 90),Z723,Z723⟩,⟨Z1897,Z6214,Z1897,Z1897⟩,⟨Z2806,(R Z7028 u116 116),Z2806,Z2806⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R Z5573 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2217,Z6570,Z2217,Z2217⟩,⟨(R u58 Z3194 58),Z7244,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4724,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1390,(R Z5844 u106 106),Z1390,Z1390⟩,⟨(R u38 Z2363 38),(R Z6760 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3324,Z7647,Z3324,Z3324⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4899,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R Z1631 u24 24),Z6082,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z6924,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3649⟩,⟨⟨(R u79 Z752 79),(R (R Z5380 u36 36) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1932 38),Z6258,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u88 Z2889 88),Z7062,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4526 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),Z5659,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2245,Z6624,Z2245,Z2245⟩,⟨(R Z3229 u122 122),(R Z7284 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4797 u86 86),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1470,Z5872,Z1470,Z1470⟩,⟨Z2401,(R Z6827 u68 68),Z2401,Z2401⟩,⟨Z3458,Z7692,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5113 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6130,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2668 u36 36),Z6971,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3759⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5416 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2016,Z6318,Z2016,Z2016⟩,⟨(R u58 Z2979 58),Z7120,(R u58 Z2979 58),(R u58 Z2979 58)⟩,Z4160⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4584 u36 36),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5748,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2312,(R Z6715 u68 68),Z2312,Z2312⟩,⟨(R u127 Z3259 127),Z7412,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4845,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R Z5986 u68 68),Z1504,Z1504⟩,⟨Z2503,(R Z6870 u68 68),Z2503,Z2503⟩,⟨Z3521,Z7742,Z3521,Z3521⟩⟩,⟨⟨Z706,(R Z5177 u106 106),Z706,Z706⟩,⟨Z1813,Z6172,Z1813,Z1813⟩,⟨(R u113 Z2744 113),Z6992,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩,⟨⟨(R Z887 u20 20),(R (R Z5521 u26 26) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z2050 40),Z6442,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3062 127),Z7158,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4402 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5560 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u58 Z2146 58),Z6534,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u63 Z3137 63),(R Z7199 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z247,Z4692,Z247,Z247⟩,⟨Z1344,(R Z5787 u36 36),Z1344,Z1344⟩,⟨Z2351,(R Z6739 u68 68),Z2351,Z2351⟩,⟨(R u127 Z3295 127),Z7573,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6038,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6906,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3615,(R Z7809 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z732 15),(R Z5348 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R Z6222 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),(R Z7034 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R (R Z5578 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z320 15),Z4756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R Z5848 u106 106),Z1401,Z1401⟩,⟨Z2367,(R Z6782 u68 68),Z2367,Z2367⟩,⟨Z3351,Z7654,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4903,Z618,Z618⟩,⟨Z1655,(R Z6092 u116 116),Z1655,Z1655⟩,⟨(R (R Z2593 u116 116) u122 122),Z6933,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,Z3704⟩,⟨⟨(R u79 Z757 79),(R Z5396 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6274,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7080,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,Z4034⟩⟩,⟨⟨⟨Z88,Z4542,Z88,Z88⟩,⟨(R u88 Z1159 88),Z5703,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2273,(R Z6662 u116 116),Z2273,Z2273⟩,⟨(R u63 Z3247 63),(R Z7290 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4811,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,(R Z5956 u68 68),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6833 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,Z7703,Z3488,Z3488⟩⟩,⟨⟨Z689,(R Z5138 u36 36),Z689,Z689⟩,⟨(R (R Z1763 u102 102) u106 106),Z6138,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6976,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3764⟩,⟨⟨Z811,(R (R Z5427 u26 26) u90 90),Z811,Z811⟩,⟨(R Z2027 u104 104),Z6342,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3018,(R Z7125 u116 116),Z3018,Z3018⟩,Z4174⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4632,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1235,(R (R Z5761 u36 36) u106 106),Z1235,Z1235⟩,⟨Z2326,(R Z6720 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3263 127),Z7434,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4851,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1514,(R Z5996 u68 68),Z1514,Z1514⟩,⟨(R u49 Z2514 49),(R Z6879 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩,⟨⟨Z711,(R (R (R Z5313 u26 26) u86 86) u90 90),Z711,Z711⟩,⟨Z1846,Z6184,Z1846,Z1846⟩,⟨Z2768,(R Z6998 u116 116),Z2768,Z2768⟩,Z3848⟩,⟨⟨Z917,(R (R Z5530 u26 26) u90 90),Z917,Z917⟩,⟨Z2107,Z6456,Z2107,Z2107⟩,⟨(R u58 Z3073 58),Z7163,(R u58 Z3073 58),(R u58 Z3073 58)⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4410 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,(R (R Z5564 u26 26) u90 90),Z1048,Z1048⟩,⟨(R u58 Z2153 58),Z6546,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u127 Z3152 127),Z7230,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4700,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1366,(R Z5822 u106 106),Z1366,Z1366⟩,⟨Z2355,(R Z6744 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3299 127),Z7635,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4886 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6050,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6911,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3619,(R Z7815 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5363 u36 36) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,Z6236,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z7045,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4484,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z5582 u26 26) u90 90),Z1096,Z1096⟩,⟨Z2235,Z6596,Z2235,Z2235⟩,⟨Z3218,Z7261,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z335 79),Z4764,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u84 Z1429 84),(R Z5852 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2384,(R Z6807 u68 68),Z2384,Z2384⟩,⟨Z3397,Z7665,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z645 79),(R Z5084 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6104,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6938,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3722⟩,⟨⟨(R u15 Z766 15),(R Z5406 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6286,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u113 Z2953 113),Z7109,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4560 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R (R Z5710 u36 36) u106 106),Z1171,Z1171⟩,⟨(R u76 Z2278 76),Z6682,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3251 127),Z7338,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4818 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R Z5960 u68 68),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6840 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z7710,Z3495,Z3495⟩⟩,⟨⟨Z694,(R (R Z5150 u36 36) u106 106),Z694,Z694⟩,⟨(R Z1789 u36 36),Z6150,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),Z6980,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5504,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6412,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u63 Z3037 63),Z7132,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4640,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1257 u26 26),(R (R Z5768 u36 36) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2330,(R Z6725 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3267 63),Z7439,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4860 u36 36),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1525 u26 26),(R Z6008 u68 68),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2526 113),Z6890,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3557,Z7761,Z3557,Z3557⟩⟩,⟨⟨Z715,(R (R (R Z5329 u26 26) u86 86) u90 90),Z715,Z715⟩,⟨(R (R Z1868 u68 68) u116 116),Z6194,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2781,Z7011,Z2781,Z2781⟩,Z3864⟩,⟨⟨(R Z941 u20 20),(R (R Z5536 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),Z6472,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,(R Z7170 u116 116),Z3091,Z3091⟩,(R Z4302 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4356,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R (R Z5543 u26 26) u36 36) u90 90),Z969,Z969⟩,⟨(R u58 Z2139 58),Z6502,(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7186,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4658 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z5777 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2343,(R Z6731 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3272 63),Z7464,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z512,(R Z4866 u36 36),Z512,Z512⟩,⟨Z1542,(R (R Z6018 u68 68) u116 116),Z1542,Z1542⟩,⟨(R u113 Z2531 113),Z6896,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3578,Z7772,Z3578,Z3578⟩⟩,⟨⟨Z720,(R (R (R Z5335 u26 26) u86 86) u90 90),Z720,Z720⟩,⟨(R u38 Z1874 38),Z6204,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7024 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4419 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5569 u26 26) u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2210,(R Z6560 u116 116),Z2210,Z2210⟩,⟨(R u127 Z3165 127),Z7239,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4716,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1387,Z5837,Z1387,Z1387⟩,⟨Z2360,(R Z6754 u68 68),Z2360,Z2360⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z607 76),Z4894,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1628 u24 24),Z6068,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z6917,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,Z7838,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1929 38),Z6252,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2855,Z7057,Z2855,Z2855⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4516 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R Z5610 u36 36) u106 106),Z1141,Z1141⟩,⟨Z2241,(R Z6618 u116 116),Z2241,Z2241⟩,⟨(R Z3226 u122 122),Z7270,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4792 u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z6821 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3420,Z7683,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5105 u26 26) u36 36) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6944,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3741⟩,⟨⟨(R u79 Z787 79),(R Z5413 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u58 Z2968 58),(R Z7115 u116 116),(R u58 Z2968 58),(R u58 Z2968 58)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4576 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),(R Z5735 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2289 u106 106),(R Z6704 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3256 127),Z7360,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4825 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z5970 u68 68),Z1500,Z1500⟩,⟨Z2493,(R (R Z6860 u68 68) u116 116),Z2493,Z2493⟩,⟨Z3505,Z7725,Z3505,Z3505⟩⟩,⟨⟨Z703,(R Z5174 u106 106),Z703,Z703⟩,⟨Z1800,(R Z6160 u116 116),Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6988,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩,⟨⟨Z864,(R (R (R Z5514 u26 26) u90 90) u106 106),Z864,Z864⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6436,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z3056 127),Z7146,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4259 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4378 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5549 u26 26) u36 36) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2143,Z6520,Z2143,Z2143⟩,⟨Z3124,Z7196,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z238 65),(R Z4672 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5784 u36 36),Z1287,Z1287⟩,⟨Z2348,(R Z6736 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R Z7483 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4879,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6032,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6901,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3602,Z7804,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z6216,Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7029,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4444 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,(R (R Z5574 u26 26) u90 90),Z1083,Z1083⟩,⟨Z2218,Z6572,Z2218,Z2218⟩,⟨(R u58 Z3195 58),(R Z7245 u116 116),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z308 15),Z4726,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,(R Z5845 u106 106),Z1392,Z1392⟩,⟨Z2364,(R Z6762 u68 68),Z2364,Z2364⟩,⟨Z3325,Z7648,Z3325,Z3325⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4900,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u88 Z1643 88),Z6084,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2573 113),Z6926,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3651⟩,⟨⟨(R u79 Z753 79),(R (R Z5381 u36 36) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1933 38),Z6260,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2900 88),Z7070,(R u88 Z2900 88),(R u88 Z2900 88)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z5662,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨(R u63 Z3234 63),Z7285,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4798 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1471,Z5890,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6829 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3462,Z7693,Z3462,Z3462⟩⟩,⟨⟨Z669,(R (R Z5114 u26 26) u90 90),Z669,Z669⟩,⟨(R (R Z1760 u102 102) u106 106),Z6132,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6972,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3760⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5420 u26 26) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2019,Z6330,Z2019,Z2019⟩,⟨(R u58 (R Z2987 u26 26) 58),Z7122,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4588 u36 36),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5749,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2316,(R Z6716 u68 68),Z2316,Z2316⟩,⟨(R u127 Z3260 127),Z7423,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4847,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,(R Z5990 u68 68),Z1508,Z1508⟩,⟨(R Z2504 u104 104),(R Z6872 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3527,Z7744,Z3527,Z3527⟩⟩,⟨⟨Z707,Z5183,Z707,Z707⟩,⟨Z1814,Z6174,Z1814,Z1814⟩,⟨(R u113 Z2745 113),Z6993,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5522 u26 26) u36 36) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2083,Z6444,Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z7159,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4404 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z5561 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u58 Z2148 58),Z6536,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u63 Z3139 63),Z7200,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z261,Z4694,Z261,Z261⟩,⟨Z1355,(R Z5818 u106 106),Z1355,Z1355⟩,⟨Z2352,(R Z6740 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3296 127),(R Z7585 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4883 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6040,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6907,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5353 u36 36) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),Z6226,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z7041,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z5579 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,⟨Z3212,Z7253,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z328 79),Z4757,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u84 Z1425 84),(R Z5849 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u38 Z2368 38),(R Z6785 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3352,Z7655,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6094,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6934,Z2594,Z2594⟩,Z3706⟩,⟨⟨(R u15 Z760 15),(R (R Z5398 u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6276,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7105,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4544,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1161 88),Z5704,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2274,(R Z6664 u116 116),Z2274,Z2274⟩,⟨(R u127 Z3248 127),Z7296,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4813 u26 26) u90 90),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1481,(R Z5957 u68 68),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6834 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,Z7706,Z3489,Z3489⟩⟩,⟨⟨Z690,(R Z5141 u106 106),Z690,Z690⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨Z2700,Z6977,Z2700,Z2700⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5430 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2028 u104 104),Z6344,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),Z7126,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4176⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4634,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1247,(R Z5764 u36 36),Z1247,Z1247⟩,⟨Z2327,(R Z6721 u68 68),Z2327,Z2327⟩,⟨Z3264,Z7435,Z3264,Z3264⟩⟩,⟨⟨(R Z481 u12 12),Z4855,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1515,(R Z5998 u68 68),Z1515,Z1515⟩,⟨(R u49 Z2515 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3538,Z7755,Z3538,Z3538⟩⟩,⟨⟨Z712,(R (R Z5317 u36 36) u86 86),Z712,Z712⟩,⟨(R (R Z1865 u104 104) u116 116),Z6186,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u38 Z2769 38),Z6999,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3849⟩,⟨⟨Z934,(R (R Z5531 u26 26) u90 90),Z934,Z934⟩,⟨Z2108,Z6458,Z2108,Z2108⟩,⟨(R u58 Z3085 58),(R Z7164 u116 116),(R u58 Z3085 58),(R u58 Z3085 58)⟩,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4412 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R (R Z5565 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2154,Z6548,Z2154,Z2154⟩,⟨(R u127 Z3153 127),Z7233,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z275,Z4706,Z275,Z275⟩,⟨Z1369,Z5833,Z1369,Z1369⟩,⟨(R u38 Z2356 38),(R (R Z6745 u68 68) u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3300 127),Z7637,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4887 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6056,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6912,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3620,Z7833,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z745 79),(R Z5365 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6242,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2847 127),Z7047,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z3994 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4494,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1097 u24 24),(R (R Z5583 u26 26) u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2236,Z6608,Z2236,Z2236⟩,⟨Z3219,Z7263,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z340 79),Z4767,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1430 76),Z5865,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,(R Z6810 u68 68),Z2390,Z2390⟩,⟨Z3412,Z7673,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),(R Z5085 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6940,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3730⟩,⟨⟨(R u15 Z767 15),(R Z5408 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1941 38),Z6288,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2955 113),Z7110,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4562 u36 36) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z5713 u36 36),Z1181,Z1181⟩,⟨Z2285,Z6684,Z2285,Z2285⟩,⟨(R u127 Z3252 127),Z7343,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,(R Z5962 u68 68),Z1495,Z1495⟩,⟨Z2454,(R Z6842 u68 68),Z2454,Z2454⟩,⟨Z3496,Z7719,Z3496,Z3496⟩⟩,⟨⟨Z695,(R Z5152 u36 36),Z695,Z695⟩,⟨Z1796,Z6152,Z1796,Z1796⟩,⟨(R u113 Z2727 113),Z6982,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5506,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6414,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z3045 127),Z7133,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4644,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R (R Z5770 u36 36) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2338,(R Z6726 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7440,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4861 u36 36) u106 106),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1526 u26 26),(R Z6010 u68 68),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2527 113),Z6891,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3559,(R Z7763 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z716,(R (R (R (R Z5330 u26 26) u36 36) u86 86) u90 90),Z716,Z716⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6196,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2790,Z7012,Z2790,Z2790⟩,Z3866⟩,⟨⟨(R u84 Z948 84),(R (R Z5537 u26 26) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2133 u106 106),Z6480,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3096,Z7173,Z3096,Z3096⟩,(R Z4306 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4360,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2140,Z6510,Z2140,Z2140⟩,⟨(R (R Z3121 u116 116) u122 122),Z7190,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4660 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z5780 u36 36),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2344,(R Z6732 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z7465 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4867 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6022 u68 68),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),Z6897,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3589,Z7785,Z3589,Z3589⟩⟩,⟨⟨Z721,(R (R (R Z5336 u26 26) u86 86) u90 90),Z721,Z721⟩,⟨(R u38 Z1880 38),Z6210,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7025,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1075,Z1075⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,⟨(R u127 Z3166 127),Z7240,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4720,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1388,(R Z5842 u106 106),Z1388,Z1388⟩,⟨Z2361,(R Z6756 u68 68),Z2361,Z2361⟩,⟨Z3320,Z7644,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z610 76),Z4896,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1629,Z6070,Z1629,Z1629⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6920,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3642,(R Z7840 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5378 u36 36) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1930 38),Z6254,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2859,Z7058,Z2859,Z2859⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4522,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,Z5652,Z1142,Z1142⟩,⟨Z2242,(R Z6620 u116 116),Z2242,Z2242⟩,⟨Z3227,Z7279,Z3227,Z3227⟩⟩,⟨⟨Z349,(R Z4795 u86 86),Z349,Z349⟩,⟨Z1452,Z5870,Z1452,Z1452⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6824 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3452,Z7689,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),Z6126,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2636 113),Z6960,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3756⟩,⟨⟨(R u79 Z788 79),(R Z5414 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1978 40),Z6312,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u58 Z2971 58),Z7116,(R u58 Z2971 58),(R u58 Z2971 58)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4578 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R Z5737 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R Z6713 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z7372,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4834,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1502,(R Z5978 u68 68),Z1502,Z1502⟩,⟨(R Z2501 u104 104),(R Z6861 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3506,Z7728,Z3506,Z3506⟩⟩,⟨⟨Z704,(R Z5175 u106 106),Z704,Z704⟩,⟨Z1808,Z6164,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6989 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5517 u26 26) u90 90),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6438 u116 116),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z3057 127),(R Z7149 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R (R Z4260 u26 26) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4384 u26 26) u36 36) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R (R Z5550 u26 26) u36 36) u90 90),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u58 Z2144 58),Z6526,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u63 Z3127 63),Z7197,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z5785 u36 36),Z1341,Z1341⟩,⟨Z2349,(R Z6737 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3293 127),Z7484,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4880,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6034,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6902,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3613,(R Z7805 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z5341 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z6218,Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R Z7031 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨Z1084,(R (R Z5575 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨(R u58 Z3196 58),Z7246,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4752 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1393,(R Z5846 u106 106),Z1393,Z1393⟩,⟨(R u38 Z2365 38),(R Z6768 u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3326,(R Z7649 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4901,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1645,Z6088,Z1645,Z1645⟩,⟨(R u113 Z2574 113),Z6927,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3661⟩,⟨⟨(R u79 Z754 79),(R Z5393 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1934 38),Z6264,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7071,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4538,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1156 88),(R Z5671 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2254,Z6656,Z2254,Z2254⟩,⟨(R u63 Z3237 63),(R Z7287 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4805,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1478,Z5918,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6830 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3463,(R Z7694 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z5128 u36 36),Z671,Z671⟩,⟨(R Z1761 u102 102),Z6134,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6973,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3762⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5421 u26 26) u36 36) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),Z6334,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 (R Z2989 u26 26) 58),Z7123,(R u58 (R Z2989 u26 26) 58),(R u58 (R Z2989 u26 26) 58)⟩,Z4168⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4624 u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1228 88),Z5750,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2318,(R Z6718 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3261 127),Z7429,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1509,(R Z5992 u68 68),Z1509,Z1509⟩,⟨(R Z2505 u104 104),(R Z6876 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3528,(R Z7745 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z708,Z5186,Z708,Z708⟩,⟨Z1815,Z6176,Z1815,Z1815⟩,⟨Z2753,Z6995,Z2753,Z2753⟩,Z3842⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2084,Z6452,Z2084,Z2084⟩,⟨Z3068,(R Z7160 u116 116),Z3068,Z3068⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4406 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5562 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u58 Z2150 58),Z6538,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3140 63),Z7216,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4696,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1356,(R Z5820 u106 106),Z1356,Z1356⟩,⟨(R u38 Z2353 38),(R Z6742 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3297 127),Z7586,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4884 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6042,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6908,Z2541,Z2541⟩,⟨Z3617,(R Z7812 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z742 79),(R Z5355 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),Z6228,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z7042,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4476 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,(R (R Z5580 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2229,(R Z6590 u116 116),Z2229,Z2229⟩,⟨Z3213,(R Z7254 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z331 79),(R Z4758 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u76 Z1426 76),(R Z5850 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2377,(R Z6789 u68 68),Z2377,Z2377⟩,⟨Z3357,Z7662,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5078 u36 36) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6935,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3718⟩,⟨⟨(R u15 Z761 15),(R (R Z5400 u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6280,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2932 49),Z7107,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4550,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1165 88),Z5705,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u76 Z2275 76),Z6668,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3249 127),Z7305,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,(R (R Z4815 u26 26) u90 90),Z406,Z406⟩,⟨Z1492,(R Z5958 u68 68),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6835 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,Z7708,Z3491,Z3491⟩⟩,⟨⟨Z691,Z5144,Z691,Z691⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6978,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z6406,Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z7129,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4178⟩⟩,⟨⟨⟨Z194,Z4636,Z194,Z194⟩,⟨Z1248,(R Z5765 u36 36),Z1248,Z1248⟩,⟨Z2328,(R Z6722 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3265 63),Z7436,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4857,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1516,(R Z6000 u68 68),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6884,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R Z7756 u116 116),Z3542,Z3542⟩⟩,⟨⟨Z713,(R (R (R Z5327 u26 26) u86 86) u90 90),Z713,Z713⟩,⟨(R (R Z1866 u68 68) u104 104),Z6188,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u38 Z2773 38),(R Z7006 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3854⟩,⟨⟨Z935,(R (R (R Z5532 u26 26) u36 36) u90 90),Z935,Z935⟩,⟨Z2109,Z6460,Z2109,Z2109⟩,⟨(R u58 Z3086 58),(R Z7167 u116 116),(R u58 Z3086 58),(R u58 Z3086 58)⟩,(R Z4298 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4414 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5566 u26 26) u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u58 Z2155 58),Z6552,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3154 127),Z7234,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z284,Z4708,Z284,Z284⟩,⟨Z1377,Z5834,Z1377,Z1377⟩,⟨(R u38 Z2357 38),(R Z6746 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3316,Z7638,Z3316,Z3316⟩⟩,⟨⟨(R u76 Z601 76),(R Z4888 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6058,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6913,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3632,(R Z7834 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5366 u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6244,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2849 127),Z7049,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u24 24),(R (R Z5584 u26 26) u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2237,Z6610,Z2237,Z2237⟩,⟨Z3223,Z7266,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5866,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6816 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3413,Z7678,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5102 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6941,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨(R u15 Z768 15),(R Z5410 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1942 38),Z6298,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2956 113),Z7112,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4564 u36 36) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5714 u36 36),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u76 Z2286 76),(R Z6692 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3253 127),Z7351,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4822 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,(R Z5964 u68 68),Z1496,Z1496⟩,⟨(R u40 Z2465 40),(R Z6846 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3498,Z7721,Z3498,Z3498⟩⟩,⟨⟨Z696,(R Z5154 u36 36),Z696,Z696⟩,⟨Z1797,Z6154,Z1797,Z1797⟩,⟨(R u113 Z2731 113),Z6983,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5509 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2038 40),Z6416,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3049 127),(R Z7134 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4648,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R (R Z5771 u36 36) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2340,(R Z6727 u68 68),Z2340,Z2340⟩,⟨(R u63 Z3269 63),(R Z7441 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4863 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1529,(R Z6012 u68 68),Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6892,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3561,Z7764,Z3561,Z3561⟩⟩,⟨⟨Z717,(R (R (R Z5332 u26 26) u86 86) u90 90),Z717,Z717⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6198,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2800 u102 102),(R Z7013 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3868⟩,⟨⟨(R u84 Z949 84),(R (R Z5538 u26 26) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2134 u106 106),Z6488,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3107,Z7177,Z3107,Z3107⟩,(R (R Z4314 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4370 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5547 u26 26) u36 36) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2141,Z6514,Z2141,Z2141⟩,⟨(R Z3122 u116 116),Z7191,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4664 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z5782 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2345,(R Z6733 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3274 63),Z7477,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4876 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6024 u68 68),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),(R Z6898 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,Z7792,Z3591,Z3591⟩⟩,⟨⟨Z722,(R (R (R Z5337 u26 26) u86 86) u90 90),Z722,Z722⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R (R Z2805 u86 86) u102 102),Z7027,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1081,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1081,Z1081⟩,⟨Z2214,Z6564,Z2214,Z2214⟩,⟨Z3177,Z7243,Z3177,Z3177⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4722,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1389,(R Z5843 u106 106),Z1389,Z1389⟩,⟨(R u38 Z2362 38),(R Z6759 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3322,Z7646,Z3322,Z3322⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4897,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1630 u24 24),Z6072,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6921,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3644,(R Z7849 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5379 u36 36) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1931 38),Z6256,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2871 40),Z7060,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1150 u24 24),(R Z5653 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2243,Z6622,Z2243,Z2243⟩,⟨(R Z3228 u122 122),Z7281,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z353,(R Z4796 u86 86),Z353,Z353⟩,⟨Z1465,Z5871,Z1465,Z1465⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6825 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3456,Z7691,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5111 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,Z6128,Z1754,Z1754⟩,⟨(R Z2645 u116 116),(R Z6968 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3758⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5415 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1983 40),Z6316,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u58 Z2977 58),Z7118,(R u58 Z2977 58),(R u58 Z2977 58)⟩,Z4146⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4580 u36 36),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5747,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2300,(R Z6714 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3258 127),Z7390,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4838,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R Z5982 u68 68),Z1503,Z1503⟩,⟨(R Z2502 u104 104),(R Z6869 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3517,(R Z7730 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z5176 u106 106),Z705,Z705⟩,⟨Z1812,Z6170,Z1812,Z1812⟩,⟨(R u113 Z2743 113),Z6990,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5520 u26 26) u90 90),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6440 u116 116),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z3061 127),Z7150,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1023,Z1023⟩,⟨Z2145,Z6528,Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z7198,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z244,Z4684,Z244,Z244⟩,⟨Z1343,(R Z5786 u36 36),Z1343,Z1343⟩,⟨(R u38 Z2350 38),(R Z6738 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3294 127),(R Z7486 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6036,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6905,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,Z7806,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5342 u36 36) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1913,Z6220,Z1913,Z1913⟩,⟨(R u63 Z2824 63),Z7032,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1085,(R (R Z5577 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2223,Z6582,Z2223,Z2223⟩,⟨Z3201,Z7249,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4754 u26 26) u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1394,(R Z5847 u106 106),Z1394,Z1394⟩,⟨(R u38 Z2366 38),(R Z6777 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3328,Z7650,Z3328,Z3328⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4902,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R u88 Z1650 88),(R Z6090 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2577 113),Z6930,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3697⟩,⟨⟨(R u79 Z755 79),(R Z5394 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6272,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2912,Z7078,Z2912,Z2912⟩,Z4032⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4540,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u88 Z1158 88),(R Z5688 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6660,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u63 Z3238 63),Z7288,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4809,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1479,(R Z5954 u68 68),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6831 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,Z7695,Z3465,Z3465⟩⟩,⟨⟨Z688,Z5134,Z688,Z688⟩,⟨(R Z1762 u106 106),Z6136,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6974,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3763⟩,⟨⟨(R u79 Z794 79),(R (R Z5426 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2025 u104 104),Z6336,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u58 (R Z2990 u26 26) 58),Z7124,(R u58 (R Z2990 u26 26) 58),(R u58 (R Z2990 u26 26) 58)⟩,Z4170⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4628,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5752,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2319,(R Z6719 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3262 127),Z7432,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z459,(R Z4849 u36 36),Z459,Z459⟩,⟨Z1510,(R Z5994 u68 68),Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3531,Z7746,Z3531,Z3531⟩⟩,⟨⟨Z710,Z5189,Z710,Z710⟩,⟨Z1817,Z6182,Z1817,Z1817⟩,⟨(R u38 Z2767 38),Z6997,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3847⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5528 u26 26) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2104,Z6454,Z2104,Z2104⟩,⟨Z3071,Z7161,Z3071,Z3071⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5563 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u58 Z2152 58),Z6540,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u127 Z3151 127),Z7227,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4698,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1364,(R Z5821 u106 106),Z1364,Z1364⟩,⟨Z2354,(R Z6743 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3298 127),Z7633,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4885 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6043,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z6909,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3618,Z7813,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z743 79),(R Z5359 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),Z6234,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z7043,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4482,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5581 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,⟨Z3217,Z7255,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z334 79),(R Z4761 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5851 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2378,(R Z6791 u68 68),Z2378,Z2378⟩,⟨Z3359,Z7663,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5081 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6102,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6936,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),(R (R Z5402 u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6282 u116 116),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u113 Z2952 113),Z7108,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4558 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R Z5709 u36 36),Z1167,Z1167⟩,⟨(R u76 Z2277 76),Z6674,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3250 127),Z7333,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4816 u26 26) u36 36) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z5959 u68 68),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6837 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R Z7709 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z692,(R Z5149 u36 36),Z692,Z692⟩,⟨(R Z1788 u36 36),Z6148,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6979 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6410,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u63 Z3025 63),Z7131,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4638,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5766 u36 36),Z1254,Z1254⟩,⟨Z2329,(R Z6723 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3266 63),Z7438,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4858,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1520,(R Z6006 u68 68),Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6889,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,Z7757,Z3553,Z3553⟩⟩,⟨⟨Z714,(R (R (R Z5328 u26 26) u86 86) u90 90),Z714,Z714⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6190,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2775,Z7010,Z2775,Z2775⟩,Z3861⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),Z6464,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z3087 58),Z7168,(R u58 Z3087 58),(R u58 Z3087 58)⟩,(R Z4300 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4416 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5567 u26 26) u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u58 Z2156 58),Z6556,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3163 127),Z7236,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4710,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1381,Z5835,Z1381,Z1381⟩,⟨Z2358,(R Z6749 u68 68),Z2358,Z2358⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z603 76),Z4890,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6914 u116 116),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z747 79),(R Z5367 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6248,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2850 127),(R Z7050 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u24 24),(R (R Z5585 u26 26) u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2238,Z6612,Z2238,Z2238⟩,⟨(R Z3224 u122 122),Z7268,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4789 u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1438 84),Z5867,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6818 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3417,(R Z7679 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5103 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6942,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5411 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 Z1943 38),Z6304,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2958 113),Z7113,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4134 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4568 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5716 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u76 Z2287 76),Z6696,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3254 127),Z7356,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4823 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,(R Z5966 u68 68),Z1497,Z1497⟩,⟨Z2477,(R Z6854 u68 68),Z2477,Z2477⟩,⟨Z3500,Z7723,Z3500,Z3500⟩⟩,⟨⟨Z697,(R Z5156 u36 36),Z697,Z697⟩,⟨Z1798,Z6156,Z1798,Z1798⟩,⟨(R u113 Z2732 113),Z6984,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5510 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2039 40),Z6426,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3050 127),Z7137,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4652 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1274,(R (R Z5772 u36 36) u106 106),Z1274,Z1274⟩,⟨Z2341,(R (R Z6728 u68 68) u116 116),Z2341,Z2341⟩,⟨(R u63 Z3270 63),Z7442,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4864 u36 36),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1530,(R Z6014 u68 68),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6893,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,(R Z7766 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z718,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z718,Z718⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z7014,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3874⟩,⟨⟨(R u84 Z951 84),(R (R Z5540 u26 26) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2135,Z6494,Z2135,Z2135⟩,⟨Z3116,Z7180,Z3116,Z3116⟩,Z4340⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25181 ok25181)
