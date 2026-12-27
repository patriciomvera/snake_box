import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 107764957872164) (lf 90117) (lf 90117)) (node (lf 94905178124558541550600218) (lf 127557845188644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 62129722499121) (lf 16912449560)) (node (node (lf 95118293049477) (lf 1044942878508122180) (lf 95118293049477) (lf 95118293049477)) (node (lf 14698537163) (lf 14496268348) (lf 14698537163) (lf 14698537163)) (lf 14020102025499227422780) (lf 123159127523406)) (node (node (lf 778267) (lf 972868788104249352) (lf 778267) (lf 778267)) (lf 136354006221012) (lf 3195173) (lf 9298113862040845713436)) (node (node (lf 15637749897) (lf 4026925076) (lf 15637749897) (lf 15637749897)) (lf 1892455) (lf 3260781) (lf 8265123247394833252438))) (node (node (node (lf 2483101701) (lf 1004411579695415334) (lf 2483101701) (lf 2483101701)) (node (lf 1581247) (lf 5369118768) (lf 1581247) (lf 1581247)) (lf 2056435) (lf 102265856147496)) (node (node (lf 3422773267) (lf 111063492853834) (lf 3422773267) (lf 3422773267)) (node (lf 1071978770998051014) (lf 118760544010310) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056415) (lf 138553095848026)) (node (node (lf 8191210140627507527822) (lf 118756383096840) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 51133398294557) (lf 3522871) (lf 8855301938875533361192)) (node (node (lf 11611226252) (lf 7248248852) (lf 11611226252) (lf 11611226252)) (lf 8121098345) (lf 3187075) (lf 107764958093380))) (node (node (node (lf 11208302727) (lf 12818202672) (lf 11208302727) (lf 11208302727)) (node (lf 1728707) (lf 108857020432432) (lf 1728707) (lf 1728707)) (lf 16712130775) (lf 15033794656)) (node (node (lf 14429642887) (lf 122610043732050) (lf 14429642887) (lf 14429642887)) (node (lf 133605092925651) (lf 127557845188700) (lf 133605092925651) (lf 133605092925651)) (lf 8657969217) (lf 927847081589604376)) (node (node (lf 1400995) (lf 8560235080896750436360) (lf 1400995) (lf 1400995)) (lf 1827023) (lf 3293509) (lf 1080969475228827712)) (node (node (lf 1071961176664227982) (lf 1044926379994693668) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7315742795) (lf 13087653934) (lf 1044940126038065160))) (node (node (node (lf 5033271307) (lf 122608834625596) (lf 5033271307) (lf 5033271307)) (node (lf 8486466157489704943750) (lf 7248511024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389615731) (lf 123157516910646)) (node (node (lf 1286173) (lf 74770817384456) (lf 1286173) (lf 1286173)) (lf 1761367) (lf 3244301) (lf 1080958479038808092)) (node (node (lf 8486322021408760414342) (lf 1044912086343614476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1876131) (lf 3178845) (lf 9150512907644345892928)) (node (node (lf 1107989974220062870) (lf 127550328635428) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7584211023) (lf 1117012562409111587) (lf 12818202644)))) (node (node (node (node (lf 1106053) (lf 6375997476) (lf 1106053) (lf 1106053)) (node (lf 35738222026781) (lf 1044926379994775590) (lf 35738222026781) (lf 35738222026781)) (lf 111225898279995991730552880) (lf 102265050841116)) (node (node (lf 774704907278172292) (lf 909835989198389318) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 13624713357) (lf 972886384317087812) (lf 13624713357) (lf 13624713357)) (lf 1007735) (lf 117661971955796)) (node (node (lf 1319067) (lf 74770146525192) (lf 1319067) (lf 1319067)) (lf 51133398278219) (lf 3326245) (lf 8855419025868775440412)) (node (node (lf 10994520702000933650442) (lf 14495907860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 16040927463) (lf 3375473) (lf 8855446079352376918102))) (node (node (node (lf 4630618117) (lf 118760074952742) (lf 4630618117) (lf 4630618117)) (node (lf 1581121) (lf 5369200688) (lf 1581121) (lf 1581121)) (lf 1990869) (lf 123156577386536)) (node (node (lf 115459056910483) (lf 1044946177043005514) (lf 115459056910483) (lf 115459056910483)) (node (lf 8781650092016033906830) (lf 118760544239686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958111) (lf 136355548954736)) (node (node (lf 4362346521) (lf 882780299124572168) (lf 4362346521) (lf 4362346521)) (lf 68725987057693) (lf 3244349) (lf 8855392010868080934952)) (node (node (lf 26941189349415) (lf 118760543928340) (lf 26941189349415) (lf 26941189349415)) (lf 108807751488355205487820840) (lf 3359103) (lf 127556167467103))) (node (node (node (lf 11208417415) (lf 12818448432) (lf 11208417415) (lf 11208417415)) (node (lf 14295801989) (lf 111056043720752) (lf 14295801989) (lf 14295801989)) (lf 16577650871) (lf 100067235512366)) (node (node (lf 1261025489527685140) (lf 127557845188703) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8929188018558074372242) (lf 17249050817) (lf 954876376337989656)) (node (node (lf 10773348921001831055364) (lf 1044909887589253128) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 12987084341976450596896) (lf 3293515) (lf 1135039059036438640)) (node (node (lf 62126769446959) (lf 3355836452) (lf 62126769446959) (lf 62126769446959)) (lf 16040943787) (lf 13087801408) (lf 1004393985764278284))) (node (node (node (lf 11476770955) (lf 891820484734795844) (lf 11476770955) (lf 11476770955)) (node (lf 7047094343) (lf 891820483057057852) (lf 7047094343) (lf 7047094343)) (lf 16980599027) (lf 131953878499386)) (node (node (lf 51131384569877) (lf 1044909887320129544) (lf 51131384569877) (lf 51131384569877)) (lf 135804250415315) (lf 3293461) (lf 8043564128240474112028)) (node (node (lf 22542605918217) (lf 76971988615180) (lf 22542605918217) (lf 22542605918217)) (lf 1990891) (lf 3318163) (lf 9298167925027583557696)) (node (node (lf 16711606441) (lf 945863679390810148) (lf 16711606441) (lf 16711606441)) (lf 16175194343) (lf 1409048) (lf 122608834625556)))) (node (node (node (node (lf 1138823) (lf 12818546724) (lf 1138823) (lf 1138823)) (node (lf 1423172670715281436) (lf 1044926379995037734) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 17181843694) (lf 119857237147676)) (node (node (lf 13892706443) (lf 122608834707526) (lf 13892706443) (lf 13892706443)) (node (lf 1654924) (lf 107759387934788) (lf 1654924) (lf 1654924)) (lf 115457138689183988937637950) (lf 136353669906516)) (node (node (lf 1826977) (lf 74772159791112) (lf 1826977) (lf 1826977)) (lf 999919527894007962) (lf 3359023) (lf 837764099965665320)) (node (node (lf 102816082665643) (lf 107756703416340) (lf 102816082665643) (lf 102816082665643)) (lf 16040911047) (lf 3506545) (lf 9150593986731289870426))) (node (node (node (lf 9463472261) (lf 882810541734133802) (lf 9463472261) (lf 9463472261)) (node (lf 140750441922720) (lf 7248248880) (lf 140750441922720) (lf 140750441922720)) (lf 2040021) (lf 11678351406)) (node (node (lf 10182981044251920580612) (lf 14967046224) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7584096337) (lf 1044953874362597450) (lf 7584096337) (lf 7584096337)) (lf 8658067577) (lf 837755296490422296)) (node (node (lf 15100813469) (lf 891787498379329544) (lf 15100813469) (lf 15100813469)) (lf 1826911) (lf 3408193) (lf 9150666016837537234984)) (node (node (lf 91277957943850287122169894) (lf 7248412692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 136905372803241) (lf 3539327) (lf 1004393985495842824))) (node (node (node (lf 1122313) (lf 127556167467056) (lf 1122313) (lf 1122313)) (node (lf 5302181895) (lf 6174670896) (lf 5302181895) (lf 5302181895)) (lf 206716307161192) (lf 119858445107246)) (node (node (lf 6107389979) (lf 12818677852) (lf 6107389979) (lf 6107389979)) (lf 51132995625029) (lf 17248952545) (lf 1080983764853276696)) (node (node (lf 30239724199943) (lf 76971182817292) (lf 30239724199943) (lf 30239724199943)) (lf 1153045214564909216) (lf 3227987) (lf 8855301948771138011194)) (node (node (lf 11289920813158002606098) (lf 14495907876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 68727060930667) (lf 16107462768) (lf 1004411577950584844))) (node (node (node (lf 13624500363) (lf 107764957970500) (lf 13624500363) (lf 13624500363)) (node (lf 5436383241) (lf 108857020432444) (lf 5436383241) (lf 5436383241)) (lf 16846315739) (lf 117660629778496)) (node (node (lf 87971467575436) (lf 74770817515528) (lf 87971467575436) (lf 87971467575436)) (lf 9076798002144061571222) (lf 3490073) (lf 8855274910680699322396)) (node (node (lf 57727112241161) (lf 4026826772) (lf 57727112241161) (lf 57727112241161)) (lf 7047258181) (lf 3473761) (lf 9150539936938691559502)) (node (node (lf 16711688361) (lf 107759387836452) (lf 16711688361) (lf 16711688361)) (lf 16040943791) (lf 12885426200) (lf 14967046164)))) (node (node (node (node (lf 1335443) (lf 105014500933670) (lf 1335443) (lf 1335443)) (node (lf 532543) (lf 93463857561642) (lf 532543) (lf 532543)) (lf 7986896947) (lf 138548935098396)) (node (node (lf 927837190347636870) (lf 1044943978019749958) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 100949364644900102929432590) (lf 118760410021956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105567) (lf 136353804124246)) (node (node (lf 1826971) (lf 1044909887320358920) (lf 1826971) (lf 1826971)) (lf 53332555817045) (lf 3227955) (lf 1116987276863143976)) (node (node (lf 8633913990596238000266) (lf 115454224334868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 15503777959) (lf 3424633) (lf 9150666047623862812768))) (node (node (node (lf 2617319431) (lf 118758665084970) (lf 2617319431) (lf 2617319431)) (node (lf 680003) (lf 118760409694256) (lf 680003) (lf 680003)) (lf 1135043461781422292) (lf 13825835086)) (node (node (lf 5838921751) (lf 127550328922192) (lf 5838921751) (lf 5838921751)) (node (lf 102158438002440724053245970) (lf 127550328897616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8658034801) (lf 837761893560287256)) (node (node (lf 319523) (lf 945830694042075144) (lf 319523) (lf 319523)) (lf 778319) (lf 3522881) (lf 1008906383632629814)) (node (node (lf 131403384971431) (lf 91262686642212) (lf 131403384971431) (lf 131403384971431)) (lf 1117024664621465768) (lf 11275624488) (lf 909801897895477256))) (node (node (node (lf 11275411590) (lf 14496292914) (lf 11275411590) (lf 11275411590)) (node (lf 1035945575865442498) (lf 14496268336) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16712016089) (lf 138550143057966)) (node (node (lf 12550643867) (lf 630578717038575624) (lf 12550643867) (lf 12550643867)) (lf 119311307530437) (lf 3227907) (lf 6715371533333206204444)) (node (node (lf 127005875364007) (lf 76971183046668) (lf 127005875364007) (lf 127005875364007)) (lf 106994141370981130044981282) (lf 3359063) (lf 9150566947541339553850)) (node (node (lf 65424633258023) (lf 7248166948) (lf 65424633258023) (lf 65424633258023)) (lf 1639378441600868458) (lf 1008922875703066708) (lf 12818087956))) (node (node (node (lf 1206980094170578948) (lf 118760409915460) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12175328519692063694914) (lf 14496170044) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2072701) (lf 136352327729216)) (node (node (lf 10738704524) (lf 1044909887320260616) (lf 10738704524) (lf 10738704524)) (lf 136903762043093) (lf 3522845) (lf 8855301932278463594524)) (node (node (lf 57727649128457) (lf 14495809556) (lf 57727649128457) (lf 57727649128457)) (lf 6778560549) (lf 3309923) (lf 8265105231896812109908)) (node (node (lf 67624059232307) (lf 127550328799268) (lf 67624059232307) (lf 67624059232307)) (lf 8855513644349823500462) (lf 14630469656) (lf 122606686879780))))) (node (node (node (node (node (lf 155653) (lf 108864469516324) (lf 155653) (lf 155653)) (node (lf 137451705688234) (lf 14496399396) (lf 137451705688234) (lf 137451705688234)) (lf 62129454063665) (lf 92369446043676)) (node (node (lf 10537246853) (lf 1044942872669577284) (lf 10537246853) (lf 10537246853)) (node (lf 15772278987) (lf 127557845188668) (lf 15772278987) (lf 15772278987)) (lf 17181942010) (lf 131955220676686)) (node (node (lf 188431) (lf 8560036922513145774088) (lf 188431) (lf 188431)) (lf 136354476007638) (lf 3227941) (lf 8043744272225569259548)) (node (node (lf 127554691580040) (lf 107756703318036) (lf 127554691580040) (lf 127554691580040)) (lf 7047274567) (lf 3309933) (lf 8855419057754612645974))) (node (node (node (lf 4630585349) (lf 91265841102886) (lf 4630585349) (lf 4630585349)) (node (lf 1564859) (lf 6174425136) (lf 1564859) (lf 1564859)) (lf 1990867) (lf 105564391079976)) (node (node (lf 5570453523) (lf 118760813355082) (lf 5570453523) (lf 5570453523)) (node (lf 999912930287337614) (lf 1044943972181082182) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056383) (lf 131956428636256)) (node (node (lf 2214830105) (lf 1044909887320457224) (lf 2214830105) (lf 2214830105)) (lf 68725718605853) (lf 3359035) (lf 9150449844055423057960)) (node (node (lf 11611226252) (lf 107757508788244) (lf 11611226252) (lf 11611226252)) (lf 66528037642281) (lf 3391869) (lf 115461539487826))) (node (node (node (lf 13355786375) (lf 12818284592) (lf 13355786375) (lf 13355786375)) (node (lf 1613893) (lf 118760543928368) (lf 1613893) (lf 1613893)) (lf 16577880279) (lf 16107536496)) (node (node (lf 14429905047) (lf 1044950569250971730) (lf 14429905047) (lf 14429905047)) (node (lf 118211795902611) (lf 14496399452) (lf 118211795902611) (lf 118211795902611)) (lf 8657838145) (lf 981890277923356696)) (node (node (lf 1315073083908046852) (lf 118756383358984) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1843297) (lf 3342661) (lf 1116998272247857216)) (node (node (lf 8781505959233624260750) (lf 91266713174052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7315742763) (lf 12215148598) (lf 1044909887320743944))) (node (node (node (lf 2885902347) (lf 14497079356) (lf 2885902347) (lf 2885902347)) (node (lf 5436399685) (lf 127550597431344) (lf 5436399685) (lf 5436399685)) (lf 8389615707) (lf 131953610063926)) (node (node (lf 33537319477269) (lf 882780298318872584) (lf 33537319477269) (lf 33537319477269)) (lf 12618104422856248672278) (lf 3293453) (lf 1116987276057837596)) (node (node (lf 8486322024707295297670) (lf 76971183144972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1925351) (lf 3244381) (lf 8043744292016778559552)) (node (node (lf 1581239) (lf 7248248868) (lf 1581239) (lf 1581239)) (lf 7584210991) (lf 1117012562409111619) (lf 12818284564)))) (node (node (node (node (lf 1138821) (lf 115461539381284) (lf 1138821) (lf 1138821)) (node (lf 68723839311931) (lf 91264834306086) (lf 68723839311931) (lf 68723839311931)) (lf 140753663541480) (lf 105563585773596)) (node (node (lf 1171471) (lf 1004413780866187334) (lf 1171471) (lf 1171471)) (node (lf 1654980) (lf 8560181070686570725444) (lf 1654980) (lf 1654980)) (lf 1007711) (lf 119860995244116)) (node (node (lf 1319063) (lf 74770817613832) (lf 1319063) (lf 1319063)) (lf 104576584825608357357961242) (lf 3162407) (lf 9298140883638609985564)) (node (node (lf 10994736881380318601250) (lf 6174408724) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 16577798375) (lf 3441009) (lf 9150593984532266614870))) (node (node (node (lf 2483200005) (lf 122610043371558) (lf 2483200005) (lf 2483200005)) (node (lf 11806492703664705601568) (lf 14496006192) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16980582629) (lf 131952670539816)) (node (node (lf 46731190542357) (lf 1044946171204460618) (lf 46731190542357) (lf 46731190542357)) (node (lf 6510223439) (lf 1044943972449714246) (lf 6510223439) (lf 6510223439)) (lf 1958079) (lf 138554572243056)) (node (node (lf 6509830169) (lf 972885280778911752) (lf 6509830169) (lf 6509830169)) (lf 68725718556701) (lf 3277117) (lf 8043744278822639026216)) (node (node (lf 25841409253391) (lf 14496170004) (lf 25841409253391) (lf 25841409253391)) (lf 132506789404841) (lf 3383707) (lf 122604673466376))) (node (node (node (lf 13355901063) (lf 6375997488) (lf 13355901063) (lf 13355901063)) (node (lf 1026937276495052932) (lf 118760812396592) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2039929) (lf 105564793733166)) (node (node (lf 1261025489527685128) (lf 127558315868264) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8929206032956583854226) (lf 17249018097) (lf 963883575726948376)) (node (node (lf 1315106069256880132) (lf 76968230027276) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 140752589668568) (lf 3457359) (lf 9150566940944269787182)) (node (node (lf 62126769446953) (lf 4026925092) (lf 62126769446953) (lf 62126769446953)) (lf 16846250187) (lf 13825761358) (lf 105012756086796))) (node (node (node (lf 13624254603) (lf 1004411581708681284) (lf 13624254603) (lf 13624254603)) (node (lf 5436399625) (lf 107757508788284) (lf 5436399625) (lf 5436399625)) (lf 16980599019) (lf 138550948364346)) (node (node (lf 51131384569869) (lf 74774038609928) (lf 51131384569869) (lf 51131384569869)) (lf 135804250415303) (lf 3326229) (lf 6863008536317934354460)) (node (node (lf 57727112241189) (lf 1044912086343876620) (lf 57727112241189) (lf 57727112241189)) (lf 8929278100447367282850) (lf 3375457) (lf 9150666030031676768320)) (node (node (lf 1581225) (lf 118760409694244) (lf 1581225) (lf 1581225)) (lf 16175194319) (lf 11677319192) (lf 6375997460)))) (node (node (node (node (lf 1204359) (lf 127556167467044) (lf 1204359) (lf 1204359)) (node (lf 1423205656265465914) (lf 1044926380263669798) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 140753663541480) (lf 123155772080156)) (node (node (lf 11745222791) (lf 1004418178912763974) (lf 11745222791) (lf 11745222791)) (node (lf 1605772) (lf 945863681135755332) (lf 1605772) (lf 1605772)) (lf 2105595) (lf 138552693194836)) (node (node (lf 1269911) (lf 945830694041813000) (lf 1269911) (lf 1269911)) (lf 1126021967331868826) (lf 3522863) (lf 864785697729937448)) (node (node (lf 129204361732267) (lf 108856349261844) (lf 129204361732267) (lf 129204361732267)) (lf 16040911015) (lf 3539313) (lf 9298167939321234718810))) (node (node (node (lf 13221568645) (lf 891817740988891178) (lf 13221568645) (lf 13221568645)) (node (lf 565315) (lf 891820483057057840) (lf 565315) (lf 565315)) (lf 2072805) (lf 12215222326)) (node (node (lf 10182981046450943836164) (lf 6376095824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728595) (lf 14496268368) (lf 1728595) (lf 1728595)) (lf 8658067569) (lf 864776894657298456)) (node (node (lf 15101075617) (lf 972886380290555912) (lf 15101075617) (lf 15101075617)) (lf 794719) (lf 3440961) (lf 837765199745728558)) (node (node (lf 91277957943850287122169870) (lf 14496268308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1117024664621465828) (lf 286744) (lf 105012487651336))) (node (node (node (lf 2751668233) (lf 107764957872178) (lf 2751668233) (lf 2751668233)) (node (lf 98531217821735768159698950) (lf 127550328799280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1693423836756623464) (lf 123156980039726)) (node (node (lf 85232590957988797898440714) (lf 127556167499880) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 51132995624981) (lf 17248952513) (lf 1117012562409111576)) (node (node (lf 88859811084653856798556166) (lf 118756651204620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 876645) (lf 3277139) (lf 8043744288718243676218)) (node (node (lf 11289920815357025861650) (lf 6174408740) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 68727060930661) (lf 16107724912) (lf 76972189941772))) (node (node (node (lf 1155085) (lf 107758515519556) (lf 1155085) (lf 1155085)) (node (lf 7046995977) (lf 118760543928380) (lf 7046995977) (lf 7046995977)) (lf 16846315707) (lf 119859653066816)) (node (node (lf 87971467575436) (lf 882780298319003656) (lf 87971467575436) (lf 87971467575436)) (lf 9076798002144061472918) (lf 3277083) (lf 9150422815860589019164)) (node (node (lf 26940786647049) (lf 107756703219732) (lf 26940786647049) (lf 26940786647049)) (lf 7047258149) (lf 3490145) (lf 9298113889528636407886)) (node (node (lf 136352328237224) (lf 118760543928356) (lf 136352328237224) (lf 136352328237224)) (lf 16040911055) (lf 13825064984) (lf 127556167467028)))) (node (node (node (node (lf 7158066364012550996100) (lf 122606686978086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516155) (lf 972886382572257322) (lf 516155) (lf 516155)) (lf 8255332403) (lf 11544100904)) (node (node (lf 1204243) (lf 1044943972181205062) (lf 1204243) (lf 1204243)) (node (lf 131405532717255) (lf 107759388033092) (lf 131405532717255) (lf 131405532717255)) (lf 2105535) (lf 123159932829786)) (node (node (lf 1237135) (lf 74774038839304) (lf 1237135) (lf 1237135)) (lf 68725987057755) (lf 3359031) (lf 1135001675372658728)) (node (node (lf 8633913991695749628042) (lf 14496006164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1908841) (lf 3449251) (lf 12818571284))) (node (node (node (lf 4765048839) (lf 122610043404330) (lf 4765048839) (lf 4765048839)) (node (lf 1614019) (lf 107758314094640) (lf 1614019) (lf 1614019)) (lf 8121147479) (lf 14228488276)) (node (node (lf 12282159251) (lf 12818677840) (lf 12282159251) (lf 12282159251)) (node (lf 102158438020455122562727954) (lf 7248511056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8658034785) (lf 864793387331960856)) (node (node (lf 352291) (lf 118756383260680) (lf 352291) (lf 352291)) (lf 1843423) (lf 3547567) (lf 864793394579767354)) (node (node (lf 855780147877691534) (lf 91263491948580) (lf 855780147877691534) (lf 855780147877691534)) (lf 1117024664621449384) (lf 1409187) (lf 74773166686216))) (node (node (node (lf 11275411588) (lf 12818546738) (lf 11275411588) (lf 11275411588)) (node (lf 963883583311200390) (lf 127557845188656) (lf 963883583311200390) (lf 963883583311200390)) (lf 2040041) (lf 105565330604086)) (node (node (lf 14698127515) (lf 630578717843881992) (lf 14698127515) (lf 14698127515)) (lf 14564368595) (lf 3260675) (lf 6862945485923151052828)) (node (node (lf 6715398561535624495238) (lf 945832893065068556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1892581) (lf 3424599) (lf 9298239979323086733370)) (node (node (lf 11437512784544503578646) (lf 107756703416356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1639378441399517284) (lf 1008926174237950042) (lf 105014500835348))) (node (node (node (lf 147336437276676) (lf 122610043617348) (lf 147336437276676) (lf 147336437276676)) (node (lf 12175256455500754599946) (lf 6174670908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727732019261) (lf 138551351017536)) (node (node (lf 270351) (lf 74774038741000) (lf 270351) (lf 270351)) (lf 136904298930391) (lf 3440927) (lf 9150512887853136592924)) (node (node (lf 11342766217) (lf 6174310420) (lf 11342766217) (lf 11342766217)) (lf 1908965) (lf 3211625) (lf 8265123246295321624660)) (node (node (lf 32439015923739) (lf 7248412708) (lf 32439015923739) (lf 32439015923739)) (lf 1974385) (lf 15033171992) (lf 12818186276))))) (node (node (node (node (node (lf 155659) (lf 122608834625572) (lf 155659) (lf 155659)) (node (lf 137451705688218) (lf 127550597431332) (lf 137451705688218) (lf 137451705688218)) (lf 111225898279995991999184976) (lf 11544002588)) (node (node (lf 11610988677) (lf 107764958199876) (lf 11610988677) (lf 11610988677)) (node (lf 13893197963) (lf 127550597431356) (lf 13893197963) (lf 13893197963)) (lf 1056887) (lf 136353267253326)) (node (node (lf 778263) (lf 765686706665242632) (lf 778263) (lf 778263)) (lf 136354476007636) (lf 3260709) (lf 8265105201110486532124)) (node (node (lf 1400875) (lf 108856349163540) (lf 1400875) (lf 1400875)) (lf 7047274535) (lf 3342701) (lf 9150566962934502342742))) (node (node (node (lf 1409392645) (lf 945860936248999974) (lf 1409392645) (lf 1409392645)) (node (lf 1564855) (lf 127550328553520) (lf 1564855) (lf 1564855)) (lf 2040051) (lf 116559507521576)) (node (node (lf 14161207443) (lf 118760812568650) (lf 14161207443) (lf 14161207443)) (node (lf 1071978770998050958) (lf 118760544108614) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2023663) (lf 136354475212896)) (node (node (lf 4362346525) (lf 74774038937608) (lf 4362346525) (lf 4362346525)) (lf 68725987057749) (lf 3522875) (lf 8043708250025619996712)) (node (node (lf 1417356) (lf 1044942872669356052) (lf 1417356) (lf 1417356)) (lf 7584161833) (lf 3416479) (lf 14497079391))) (node (node (node (lf 11208351879) (lf 107764957872176) (lf 11208351879) (lf 11208351879)) (node (lf 11953940565910645915652) (lf 1044943972181000240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577781975) (lf 16644407416)) (node (node (lf 963870385950048390) (lf 14497079388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 133605361377491) (lf 127557845221480) (lf 133605361377491) (lf 133605361377491)) (lf 17249050865) (lf 1008911876090232856)) (node (node (lf 1315106069458231330) (lf 1044953869933412360) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 12987084341976450695200) (lf 3342663) (lf 1008919577772163150)) (node (node (lf 35737416622121) (lf 93462515236900) (lf 35737416622121) (lf 35737416622121)) (lf 7181262891) (lf 12483584058) (lf 74774039224328))) (node (node (node (lf 5033517067) (lf 12818546748) (lf 5033517067) (lf 5033517067)) (node (lf 7047012421) (lf 5369200690) (lf 7047012421) (lf 7047012421)) (lf 8389615675) (lf 136351656640566)) (node (node (lf 33537050976269) (lf 74772159561736) (lf 33537050976269) (lf 33537050976269)) (lf 12618104422856248573974) (lf 3326221) (lf 6862972507520915324956)) (node (node (lf 1384489) (lf 118756651532300) (lf 1384489) (lf 1384489)) (lf 1990887) (lf 3277149) (lf 8855401031261475225664)) (node (node (lf 1499305) (lf 891820483057057828) (lf 1499305) (lf 1499305)) (lf 7449731119) (lf 10469212184) (lf 107764957872148)))) (node (node (node (node (lf 1204357) (lf 14497079332) (lf 1204357) (lf 1204357)) (node (lf 68723570860061) (lf 972886382303821862) (lf 68723570860061) (lf 68723570860061)) (lf 140753663541480) (lf 113260167282716)) (node (node (lf 5301985295) (lf 108864469598278) (lf 5301985295) (lf 5301985295)) (node (lf 13557596300) (lf 118760409792580) (lf 13557596300) (lf 13557596300)) (lf 974959) (lf 123159530176596)) (node (node (lf 1319055) (lf 882780298319101960) (lf 1319055) (lf 1319055)) (lf 120410684874907) (lf 3162411) (lf 9298167905236374257692)) (node (node (lf 10994736874783047434250) (lf 127550328537108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15638257863) (lf 3457393) (lf 9298167937122211463254))) (node (node (node (lf 4630683653) (lf 105014501277734) (lf 4630683653) (lf 4630683653)) (node (lf 96718788228421268288176160) (lf 6174507056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 2072825) (lf 136350717116456)) (node (node (lf 46730922074117) (lf 115455096930384) (lf 46730922074117) (lf 46730922074117)) (node (lf 7583965263) (lf 118760812445770) (lf 7583965263) (lf 7583965263)) (lf 1827007) (lf 138555109113976)) (node (node (lf 6510092321) (lf 8560172030501967134728) (lf 6510092321) (lf 6510092321)) (lf 12839366271999406669852) (lf 3350935) (lf 8855446054063609479208)) (node (node (lf 61026049810471) (lf 6174670868) (lf 61026049810471) (lf 61026049810471)) (lf 132506789388457) (lf 3473791) (lf 105012487553032))) (node (node (node (lf 13356032135) (lf 14497079344) (lf 13356032135) (lf 13356032135)) (node (lf 5839118407) (lf 115454224498736) (lf 5839118407) (lf 5839118407)) (lf 1693423836756623464) (lf 116559910174766)) (node (node (lf 3959660571) (lf 14497079404) (lf 3959660571) (lf 3959660571)) (lf 8929206034056095482002) (lf 17249018081) (lf 1117005965339246616)) (node (node (lf 1368103) (lf 76969035333644) (lf 1368103) (lf 1368103)) (lf 123709958062240) (lf 3490127) (lf 8265105215404137693238)) (node (node (lf 1369155862660497448) (lf 107756703318052) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 16846250155) (lf 14631067738) (lf 105012756103180))) (node (node (node (lf 11476885643) (lf 909834889686761540) (lf 11476885643) (lf 11476885643)) (node (lf 7047012361) (lf 118760409694268) (lf 7047012361) (lf 7047012361)) (lf 16980599003) (lf 113262583201856)) (node (node (lf 85837127663781805736280084) (lf 747672307484622856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9076798002144061571270) (lf 3375385) (lf 7084387479601361141788)) (node (node (lf 26940786663433) (lf 118756651794444) (lf 26940786663433) (lf 26940786663433)) (lf 1876069) (lf 3408225) (lf 9298239982621621616704)) (node (node (lf 2040001) (lf 107758314094628) (lf 2040001) (lf 2040001)) (lf 16175194287) (lf 12214255640) (lf 14965932052)))) (node (node (node (node (lf 1335431) (lf 12818677796) (lf 1335431) (lf 1335431)) (node (lf 1423205656064114716) (lf 882798990016774186) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 17181843688) (lf 131951865233436)) (node (node (lf 13892706439) (lf 118760544133190) (lf 13892706439) (lf 13892706439)) (node (lf 1695823) (lf 118760409890884) (lf 1695823) (lf 1695823)) (lf 2105591) (lf 119861129461846)) (node (node (lf 1269903) (lf 118756382998536) (lf 1269903) (lf 1269903)) (lf 1126021967331803290) (lf 3244337) (lf 1008900885806055464)) (node (node (lf 6862972516324592599178) (lf 111055640952852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16577781959) (lf 3252619) (lf 9150666044325327929434))) (node (node (node (lf 13221601413) (lf 105014769614890) (lf 13221601413) (lf 13221601413)) (node (lf 581699) (lf 107757508788272) (lf 581699) (lf 581699)) (lf 2072789) (lf 12483657786)) (node (node (lf 3691192343) (lf 14966030416) (lf 3691192343) (lf 3691192343)) (node (lf 50033618231379) (lf 127557845188688) (lf 50033618231379) (lf 50033618231379)) (lf 8658067553) (lf 981870486713761816)) (node (node (lf 123158188531868) (lf 8560181037701221892104) (lf 123158188531868) (lf 123158188531868)) (lf 778331) (lf 3473729) (lf 864786797510000686)) (node (node (lf 91277957943850287122137102) (lf 127557845188628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1080992019110461608) (lf 548888) (lf 882780300131205128))) (node (node (node (lf 9195012228) (lf 122608834625586) (lf 9195012228) (lf 9195012228)) (node (lf 127008023109831) (lf 115454895603760) (lf 127008023109831) (lf 127008023109831)) (lf 206716776947816) (lf 131953073193006)) (node (node (lf 10537361555) (lf 127550597431391) (lf 10537361555) (lf 10537361555)) (lf 46734814781461) (lf 17248821441) (lf 1135026961187029016)) (node (node (lf 96218610196615) (lf 76969840771084) (lf 96218610196615) (lf 96218610196615)) (lf 942181) (lf 3293523) (lf 8265105217603160948794)) (node (node (lf 1499191) (lf 127550328537124) (lf 1499191) (lf 1499191)) (lf 13429788193594314408036) (lf 16644333688) (lf 122610043158540))) (node (node (node (lf 147335430619140) (lf 122608700489796) (lf 147335430619140) (lf 147335430619140)) (node (lf 7047094281) (lf 1044943972181000252) (lf 7047094281) (lf 7047094281)) (lf 16846250203) (lf 123158187999296)) (node (node (lf 10738704538) (lf 74772159692808) (lf 10738704538) (lf 10738704538)) (lf 9076798001593970114710) (lf 3391773) (lf 7600923335263932383260)) (node (node (lf 57727649128485) (lf 5369004052) (lf 57727649128485) (lf 57727649128485)) (lf 7315693637) (lf 3514795) (lf 9150548944137946316878)) (node (node (lf 1531963) (lf 14496170020) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 14227767320) (lf 12818677780)))) (node (node (node (node (lf 872488965) (lf 105014501015590) (lf 872488965) (lf 872488965)) (node (lf 516151) (lf 118758664962090) (lf 516151) (lf 516151)) (lf 7718199347) (lf 95668786282536)) (node (node (lf 3422724115) (lf 108864469827654) (lf 3422724115) (lf 3422724115)) (node (lf 113813078204559) (lf 1044942872938086468) (lf 113813078204559) (lf 113813078204559)) (lf 2056439) (lf 131956025983066)) (node (node (lf 1564823) (lf 882780298319200264) (lf 1564823) (lf 1564823)) (lf 53332555816989) (lf 3424567) (lf 7084387486198430908456)) (node (node (lf 11611226252) (lf 6174507028) (lf 11611226252) (lf 11611226252)) (lf 8121032807) (lf 3506553) (lf 105014769737770))) (node (node (node (lf 9597689991) (lf 105014769713194) (lf 9597689991) (lf 9597689991)) (node (lf 1630403) (lf 1044942872669356080) (lf 1630403) (lf 1630403)) (lf 8121147447) (lf 14362706006)) (node (node (lf 14429642899) (lf 7248535632) (lf 14429642899) (lf 14429642899)) (node (lf 102158438020456222074355730) (lf 127550597431376) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8658034753) (lf 981886979388424216)) (node (node (lf 417827) (lf 1044909887320621064) (lf 417827) (lf 417827)) (lf 1827035) (lf 3227973) (lf 1080966176693944378)) (node (node (lf 1071961176664260774) (lf 882796790993436708) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1925227) (lf 1597612) (lf 118756383383560))) (node (node (node (lf 1138699) (lf 127550328922162) (lf 1138699) (lf 1138699)) (node (lf 1035941177349128326) (lf 14496399408) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2040025) (lf 117659958689846)) (node (node (lf 14698111123) (lf 74769206771720) (lf 14698111123) (lf 14698111123)) (lf 14295916741) (lf 3285391) (lf 8264898035527627112476)) (node (node (lf 8486322024707362447522) (lf 118756651433996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1925349) (lf 3490135) (lf 7822347334334842257472)) (node (node (lf 11437512784544503480342) (lf 111055640952868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1639378441600868452) (lf 1080983764853276707) (lf 105014769303572))) (node (node (node (lf 95118293049483) (lf 107764958068804) (lf 95118293049483) (lf 95118293049483)) (node (lf 12175328519691862294538) (lf 127550328799292) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 70926889492541) (lf 117661569302606)) (node (node (lf 778273) (lf 747672308155727880) (lf 778273) (lf 778273)) (lf 136904298930389) (lf 3490079) (lf 8043735265026314502172)) (node (node (lf 15637749927) (lf 91263491948564) (lf 15637749927) (lf 15637749927)) (lf 15638241477) (lf 3178861) (lf 9298140914424935563348)) (node (node (lf 67623924949035) (lf 115454895603748) (lf 67623924949035) (lf 67623924949035)) (lf 62129722695761) (lf 16107044888) (lf 12818202660))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12818448420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1126004372998013082) (lf 91264834207782) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 111225898279995991998988336) (lf 95667980976156)) (node (node (lf 11611119757) (lf 107759388057668) (lf 11611119757) (lf 11611119757)) (node (lf 8634058124478159274122) (lf 891820483728162884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1056863) (lf 138552290541646)) (node (node (lf 86441664369572614215221262) (lf 972870987127537672) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1794139) (lf 3309861) (lf 8265123215508996046876)) (node (node (lf 32438747488267) (lf 5369102356) (lf 32438747488267) (lf 32438747488267)) (lf 6912794663) (lf 3285391) (lf 9298140915524447191126))) (node (node (node (lf 2483134469) (lf 1004418176765280294) (lf 2483134469) (lf 2483134469)) (node (lf 1564847) (lf 107756703416368) (lf 1564847) (lf 1564847)) (lf 2072819) (lf 119858042454056)) (node (node (lf 14161240211) (lf 122610043666506) (lf 14161240211) (lf 14161240211)) (node (lf 1071978770998018190) (lf 1044953874094161990) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023615) (lf 138553498501216)) (node (node (lf 6509830173) (lf 7305793433487435923464) (lf 6509830173) (lf 6509830173)) (lf 53332555767837) (lf 3178813) (lf 8265096200508301541416)) (node (node (lf 1433647) (lf 107759387836436) (lf 1433647) (lf 1433647)) (lf 8121032745) (lf 3539325) (lf 12818571356))) (node (node (node (lf 13355835527) (lf 122608834625584) (lf 13355835527) (lf 13355835527)) (node (lf 15369674949) (lf 108858899480624) (lf 15369674949) (lf 15369674949)) (lf 16577781943) (lf 16912842876)) (node (node (lf 13745439023113) (lf 127557845901416) (lf 13745439023113) (lf 13745439023113)) (lf 8929206034056162730178) (lf 17249050849) (lf 1080969471201902616)) (node (node (lf 10773348921001831055364) (lf 118756383490056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 106390194929471084095471648) (lf 3244363) (lf 1117024660526923888)) (node (node (lf 62125695688745) (lf 93465736462372) (lf 62125695688745) (lf 62125695688745)) (lf 16040943819) (lf 12886237248) (lf 105012755857420))) (node (node (node (lf 9597722763) (lf 12818677820) (lf 9597722763) (lf 9597722763)) (node (lf 4765294601) (lf 107759387836466) (lf 4765294601) (lf 4765294601)) (lf 8255135803) (lf 105565599039546)) (node (node (lf 51129237020685) (lf 118756382769160) (lf 51129237020685) (lf 51129237020685)) (lf 119311441748167) (lf 3277077) (lf 7822203199355556839452)) (node (node (lf 26940786663461) (lf 118756651696140) (lf 26940786663461) (lf 26940786663461)) (lf 1892515) (lf 3342685) (lf 8855446067257749012544)) (node (node (lf 2039991) (lf 107757508788260) (lf 2039991) (lf 2039991)) (lf 16175194347) (lf 11274616856) (lf 107758515421204)))) (node (node (node (node (lf 1335429) (lf 14967046180) (lf 1335429) (lf 1335429)) (node (lf 68723839311901) (lf 118758396526630) (lf 68723839311901) (lf 68723839311901)) (lf 16175186152) (lf 116558702215196)) (node (node (lf 11745222795) (lf 108858027147334) (lf 11745222795) (lf 11745222795)) (node (lf 13557596300) (lf 1044942872669454404) (lf 13557596300) (lf 13557596300)) (lf 974943) (lf 131955623329876)) (node (node (lf 1564833) (lf 891787497708060680) (lf 1564833) (lf 1564833)) (lf 1126021967331868874) (lf 3244331) (lf 9298239962830412316700)) (node (node (lf 10994736881380117200906) (lf 7248150548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15638257831) (lf 3482023) (lf 8855446081551400173658))) (node (node (node (lf 4630814725) (lf 105014769352746) (lf 4630814725) (lf 4630814725)) (node (lf 11806492703664705503264) (lf 127550328635440) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 2040037) (lf 138549740404776)) (node (node (lf 10182728842672787832836) (lf 14496292944) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62128917192783) (lf 118760812544074) (lf 62128917192783) (lf 62128917192783)) (lf 9445859000902036996286) (lf 783712100156669976)) (node (node (lf 12953329821) (lf 882780301003620360) (lf 12953329821) (lf 12953329821)) (lf 12839492374438441861148) (lf 3375425) (lf 9150593959243499175976)) (node (node (lf 91276186993368266130636814) (lf 127550328799252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 136904835899561) (lf 3506559) (lf 860278797419986952))) (node (node (node (lf 7305658333200028598407) (lf 14967046192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912860231) (lf 14496170032) (lf 6912860231) (lf 6912860231)) (lf 206716776947830) (lf 117659421818926)) (node (node (lf 6107144219) (lf 127550328922204) (lf 6107144219) (lf 6107144219)) (lf 1744981) (lf 17249018049) (lf 1135020364117164056)) (node (node (lf 30239724216359) (lf 76969840640012) (lf 30239724216359) (lf 30239724216359)) (lf 140752589668512) (lf 3162451) (lf 9150566945342316298294)) (node (node (lf 11289668611578869858322) (lf 5369102372) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 15772246187) (lf 15033720928) (lf 882810539720867852))) (node (node (node (lf 13624369291) (lf 909834883244310596) (lf 13624369291) (lf 13624369291)) (node (lf 7047094341) (lf 1044942872669356092) (lf 7047094341) (lf 7047094341)) (lf 16980598971) (lf 116561118134336)) (node (node (lf 85837127663781805736280076) (lf 74770012209160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8191327264458147414166) (lf 3424537) (lf 8264979100320919928860)) (node (node (lf 57727649128487) (lf 3221520404) (lf 57727649128487) (lf 57727649128487)) (lf 7315726437) (lf 3440993) (lf 9298276011418640646208)) (node (node (lf 2039977) (lf 1044942872669356068) (lf 2039977) (lf 2039977)) (lf 16040943823) (lf 12482723864) (lf 14497079316)))) (node (node (node (node (lf 1204363) (lf 105014500917286) (lf 1204363) (lf 1204363)) (node (lf 1564735) (lf 93464662769706) (lf 1564735) (lf 1564735)) (lf 1990771) (lf 136349911810076)) (node (node (lf 13892968591) (lf 122610043633734) (lf 13892968591) (lf 13892968591)) (node (lf 100949364644900102929465358) (lf 1044953873959944260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105583) (lf 131955757547606)) (node (node (lf 1564827) (lf 74772965097480) (lf 1564827) (lf 1564827)) (lf 9224371956382669815962) (lf 3162419) (lf 1080958479844114472)) (node (node (lf 8633859947400709554314) (lf 5369200660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16577781927) (lf 3375481) (lf 9298239996915272777818))) (node (node (node (lf 107761535877253) (lf 118760074985514) (lf 107761535877253) (lf 107761535877253)) (node (lf 614467) (lf 945863679390810160) (lf 614467) (lf 614467)) (lf 1876181) (lf 12886310976)) (node (node (lf 5838675991) (lf 127556167467088) (lf 5838675991) (lf 5838675991)) (node (lf 102157552558725185994768402) (lf 14496399440) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8658067521) (lf 1008892084880637976)) (node (node (lf 303139) (lf 972888579313844232) (lf 303139) (lf 303139)) (lf 778327) (lf 3506497) (lf 864791195556511798)) (node (node (lf 96218744414351) (lf 127550597431316) (lf 96218744414351) (lf 96218744414351)) (lf 1117020816129425576) (lf 10940022812) (lf 1004411577682149384))) (node (node (node (lf 92368171745412) (lf 14497079346) (lf 92368171745412) (lf 92368171745412)) (node (lf 118211393151111) (lf 115455969345584) (lf 118211393151111) (lf 118211393151111)) (lf 2105593) (lf 136351119769646)) (node (node (lf 10537361547) (lf 630578715964833800) (lf 10537361547) (lf 10537361547)) (lf 51132995510293) (lf 3219847) (lf 774711505353768988)) (node (node (lf 127005338443943) (lf 76969840869388) (lf 127005338443943) (lf 127005338443943)) (lf 942187) (lf 3342675) (lf 8855419042361449857082)) (node (node (lf 30239992635415) (lf 7248150564) (lf 30239992635415) (lf 30239992635415)) (lf 1639371844329750628) (lf 16644595832) (lf 105012756447244))) (node (node (node (lf 147336437276682) (lf 945863680263340100) (lf 147336437276682) (lf 147336437276682)) (node (lf 1663051) (lf 1044946171204288572) (lf 1663051) (lf 1663051)) (lf 16846119099) (lf 131954281152576)) (node (node (lf 10537353356) (lf 118756382900232) (lf 10537353356) (lf 10537353356)) (lf 123709622509781) (lf 3490077) (lf 8265006121918684200988)) (node (node (lf 57727112224777) (lf 115454224138260) (lf 57727112224777) (lf 57727112224777)) (lf 7315693605) (lf 3539297) (lf 9298276019115222040654)) (node (node (lf 33539064487979) (lf 6174670884) (lf 33539064487979) (lf 33539064487979)) (lf 16040714415) (lf 14362001432) (lf 105014500835364)))) (node (node (node (node (lf 1409359877) (lf 882810541465698342) (lf 1409359877) (lf 1409359877)) (node (lf 516143) (lf 107756703334448) (lf 516143) (lf 516143)) (lf 2023667) (lf 100066832859176)) (node (node (lf 5570207763) (lf 122608834936902) (lf 5570207763) (lf 5570207763)) (node (lf 131405532684431) (lf 972888583474593862) (lf 131405532684431) (lf 131405532684431)) (lf 2056431) (lf 136354072559706)) (node (node (lf 1564815) (lf 74772159889416) (lf 1564815) (lf 1564815)) (lf 68725718605909) (lf 3506487) (lf 9297996775047603634216)) (node (node (lf 1417386) (lf 127550328635412) (lf 1417386) (lf 1417386)) (lf 8121032805) (lf 3539321) (lf 12818571314))) (node (node (node (lf 10134560903) (lf 1044940128319766570) (lf 10134560903) (lf 10134560903)) (node (lf 1663171) (lf 107759387836464) (lf 1663171) (lf 1663171)) (lf 7986667575) (lf 14631141466)) (node (node (lf 12282159239) (lf 118761349439570) (lf 12282159239) (lf 12282159239)) (node (lf 120410953392339) (lf 118761349414994) (lf 120410953392339) (lf 120410953392339)) (lf 8657969249) (lf 1135009369000722456)) (node (node (lf 1368227) (lf 74774039101448) (lf 1368227) (lf 1368227)) (lf 1827031) (lf 3260741) (lf 1116994973712973882)) (node (node (lf 1071961176664260750) (lf 91264834125860) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8255283307) (lf 11678277678) (lf 122610043125768))) (node (node (node (lf 2885787659) (lf 107764957872188) (lf 2885787659) (lf 2885787659)) (node (lf 1035945575395639430) (lf 127550328897584) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712016089) (lf 119858981978166)) (node (node (lf 14698373275) (lf 74770012078088) (lf 14698373275) (lf 14698373275)) (lf 14564368581) (lf 3318163) (lf 981879287236476956)) (node (node (lf 8486285992611741450374) (lf 76971988353036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1990885) (lf 3391835) (lf 8855365002464456196160)) (node (node (lf 12282290327) (lf 5369200676) (lf 12282290327) (lf 12282290327)) (lf 1957999) (lf 1080983764853276739) (lf 12818186260))) (node (node (node (lf 11610988683) (lf 107758515617860) (lf 11610988683) (lf 11610988683)) (node (lf 99740291233317385788735498) (lf 7248412732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68726792364093) (lf 119860592590926)) (node (node (lf 221207) (lf 747672310303211528) (lf 221207) (lf 221207)) (lf 123159866687700) (lf 3178789) (lf 8265096193911231774748)) (node (node (lf 128104447402121) (lf 93462515236884) (lf 128104447402121) (lf 128104447402121)) (lf 1876165) (lf 3244397) (lf 9298167936022699835476)) (node (node (lf 94905178124558541550665754) (lf 14496268324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129722695729) (lf 16643981336) (lf 12818284580))))))
set_option maxRecDepth 524288 in
private def p16004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cde0218054845b083c25b822c966b0ca425a81dc89f306442498497040e045427c4b3389f2127c103420188ca0802598c37f0a312cbe2688b22965b15e42984b1d86922c740654b2b80a205340c14b29837607041f8819889e308ac27880ca8b4f093421f80b905c9101e1f181c9080d13e60c881be880f16c42d1840688cf13e42d340d181a2119c1004b278082057a592c38f02bd2c8e098834e95ff036c18a4af987c20a5a57ac28106292b4e14082a4958f0a0406f84770629275605580ec8b6304942d7c4c1045916b6073898c8b57130c1168aeb03b916a61bd83b68b4b161c20442b989860ae22d1c5390b2513c627885368b2315cc2c845a187da06fa2cdc37d071a0eda185c463061516562bc856c8b1f05c44ea458d820e13ea2bac4b506522c822b4c3ed0379149629285768a9b246c1ba890c81f3071c07c434589760d1229dc02515a50d1e10c8af8846708cc57f427f878a2bd20e7c4d30821052609b8148827b04f40e74143826e050a117c219045d06ce10f81b2831704ec0c5418f8276063a0c6c13b031908de11b827e83bb0ccc1a34153843a077209cc13902a506be10f81ae8363087c0d84145826e05120c4c13b0311074e09e81d285730864563422b843208aa122c2330489094e11c82b8846b08d412942bd84720af215bc239056d0a5e19c82968a7314ec29c45258a761492290c53b0a41144e29d8512820f15d408344f78aea13da296c5750a9913c62ba84f08a1314b428444e58a5a1392271c56909c515562b485548b0f163c2c6454b8b1e152a2adc59b0ab515e62d285a28abf16942af44f38b5613ca2acc5ab0ab1148e2d585228a3716ac28d40d38b0e034a2b2c5870ac914ae2c3852a8ac716542b145478b2a151a294c5950a5114562ca851489c31654270454f8b42153a248c5ad092113f62d8849089f716bc24844f38b5212421acc57906b1041e27e810689b713ec08340d389e6034a003c4db000d136626c800683ff086c0ff420184360802185c33506150b8e19b82e285cb0cdc172429986720a6213dc23704f509f611b827c84f308dc13c42bb84720aea590c3330689262e096898a962b088c58a424b8476092a02dc33d00b5058609f8160961b0504586497b844625ea0dac4c3036910561138414837b089c0de41c3844e070a154c341055106560a08194832f05040cb430f867a0c3a143c23f050d0a8e1a082a285430d0415042a786820a9a0f0c22503c1080e111820282c704fc0b1419982820662166c2410599056e09f815a84bf08f412f42f5867e0bd2179c33f05e50bc619f82f0833705040cd425d847a097212cc23d04b1096e11e825a8597090416542ed867e0bb2177c33f05dd0c5e19e831686270cf41894311867a0c4218ac33d06290d3619d834c86970cec1a5434f86760d3a130c23d04c10b1e12082c6961305045844afb825e2bea1ecc13f07b12c7e0648b1d8ade13be2cd84ee8a3f147c2aec5750ab914762cd851c96370fb42064b19825e08c2130c04d0732098258bc093011e006a4c5c33309860d124afc98b145a03944af44f589860c9c05589fd09ea049410480cd01d913e629d84f8962b11bc101434986660d22125c03304952c4e1c783b696230fa41f3836a961f15bc2ccc59b0b3127f61998127064e0d12371c9fd0dc52c3611f83cf06d527f63a182090e7d0816111820482c301040b042c7867a0cfc1634397872e0e4c25741d1827a07424bdc46f040925de4fe897705a225ea4fec2d705aa27f2164c24105912c2e11e838d04b9057609f838f02b9081e111820696130f3c03881988383089c0e04b078c3a188c0e4862a960b0fd41f8836a960712cc2404b01844610841014aff86ea09122a0c5690a8113a62b484e889d714b42754a31873228c257ec4c9090504ce26a813304612bee264823095f312dc1154ae180be2b8257bc23d06820cfc1304af580ca063228bc5a10a2d2bce0e381cb0c95076e10e81da836b08640da45118b56144227ac56d08d7169427a446988d611a41b54af1939e281c0b4891082bf04fc0af4a31827e28c2577c46d09052bb61f181c708110a961a0809705492bae29b85738aea15ca0dac12d045d03e610e814f07c606d408181dc81ef03dc08480f882930dcc0a44ae987da1042573c46f095d2b962bf850295c715642d584ec95c3007403a4adf87fe0f5a56ec3fd15b70f041eb414b826e052a29ec53d0aff16542bf4ad98022002c02a4ad781662b5628284e78b0e139a569c0e700f52b460658453159f13c42ba859c959b0fac208441587da07021eec21d016a10f40ee84530a3616ac2cb405b88da0c4a02cc05b001201621a8c33b06a10f661c7817d03be01240b0435387ba0d4c1ec440f881e125c20a457b87820f6a152c3f7054906fe11381be8a930d04152450d8a9214322a9c5a10a19137626e855289af135c2bd45498b4215f20ddc2270375137e26f85488a17168428545198476092a287c5190b2a143a565c0bd0182006a564c0bf0176006a118c221046128c602681608ba70cf414082a4845b08641164147826e051a2e4c49b0926036410245c18b9217042e9494b929610041fe8a2e929728c42018a848b8307242e048d98392195a46bc8d911ae0074010894a91af236446e802711ad236600f802500562362563c12d0455) (ReplayFast.packedGroup 6 0x62e2248b6481c7052c10a85290a0502be05181d3015e052a069c167028d018e27580d301c6018a0c4c4bd027b08ac083c7d9089d038e16787ae81a7018c27587e50056034c0a583771109034e42f88530fca027401582cf0a0e13a405980e910f902be28b84fe81430de4017814a80c713ac031885f005e0de405085070a82219c11987e305ae2192050c15d028e059c421406389d6018c3e787cd0f8e00bc1bc814b0a0e13a404e80a101660b5c3eb40a181d21f5a031c4eb01a61f9401588530f4205740c4888506ee052c27f85070a0a140c28085530a2e13a42bf84d700c620c43e0835d06d2211421c81670896116c44083850751018e295809d02ba085c0fb83c301c6074c09e818b031e11f423d841903ae06a40d681ab00c613ec0578107024602820c4c7e508f2221401587a106ee052c27f85050a06154c28b852b0afe038c41888350f81038e04e815d042e07dc1e1818b031e074c1098215027a0f540d681ab00c6106420d84c101c6075c2c640d381a61f840c4821105ae216a108c7e102ba043c08b822710b603d407486e7035221020c4c02f06f2052c283854110060912069c02f06f2052c281857f09fe145c2a987af0d72034c3ee87c10fea0ef41ae83690fbe0f6c56f84790fe6116c21c40d383ee034c0c5818906ae00140e940d38ffa0572050c1f70a56084409484b7045e14dc297810709e60284031846301a51ae601783790296140c2bf85050a56141c27484ff0a2e154c0ae8223042e027416b880303ee04f40e981d703b20d5c20b841b0316063c0a781a9035a06ac03188d10d7220fc21c837b0d7e11f405780ab042204a411785330a6e13bc08380cb04e61ea2057c223044202bc10786ba8d7f085405586be8d73088c10b822103de10b422e871f0e3a1ae43d2847d02521632401c02f06f2052c281857f10061f041de835d06d2201c466845d0f820d741b1880b102e234a405c26f1175201e1ed84790872117422d884d15be231a401c2d710791ff60d487de8fb314e42cf44eb90021f643fe84eb059e0b54405880d08ba0c041738803100d13ae04e87ff102a0dd4275483f88f20f6a273c0b309ce14fc1224835877a0f6a408c3090575200e131880289d700b4122854309d602cc07488109067142c09c44a3805e128a29ec2450a7a0f5a40bc4ab093610441d94813880221c23e0c223044e20a2251c1471736141a0aec7c102ba128c40b883f1112209441a8813078609a4419481382ba0ff44098373114120d641f8889104a20d41e188489113204c0ae83730946205c44c888d11120ff41e088a1828a227657283d69133057413488a1078221260ae881306e60514281857f15be212241fc15d1026128c0b2817502ee2e0c3d947c18946057440b889d04d222ea0aec81302ba128c3e08b8302ca21444698377107e0514281857f116e0f5a3e0c15d0f82057425188171746226241fc3c3078220fc41288a88a1f07dc28748b7880222da1d4c3ff0751204e0ae88130946205c4018269100d2e8e13588b69743108c1644b9f86f60b7c28c47db88fe1f6a0aec4a3044a089c0be815c973b11641d94b99959e0322416c19b033d20a6034819a904b088c113881f879e01c40cd41498042052240ec4ff0289206627480b28163027405845558aaa141a40bc225044e1fde1cc804d02c51f6e1bb814b15ca15ea251c4a30fb51ebe0178379048a150c284814a894720a43d782cf0946126c22e882d05ae0b4c40f882506fe108c24184388f5f20b440c87f700562e643d7850709d2207405947af8f5e1fdc40b8b7c97331fdc0158b99103e0de45ce850702952e763fb837900562e6e2a0824497330dfc12582df10512076074881c972f108c21c4819813a2062289cb8f00e9143e0008003031e143c0e944fd87c606c428984fc972b088c1138194972703943024b9186de2b7a5c7c4e10a052b561be8518832b01a40ca40b181622b540a44b8d85ce2e2e1c6825e971310740518252970f0dfc16f824a970b0dfc125481782e6205a28fc51f05c92e0e11282270082056a5c0c21b08ca13ca5bfc51b0a5d06f60a0813f03792df6015814282af06fc0e0819302ae0daa5bdc49505e52de621d844c96ef04342a44b7582260c5a1f2c08d07c92dce06f84770625165625a859496e3131c1a74447888e078205cc43f0172054a5b7c20d0e790b8e05b843b05c52db6522826714792dae531894902e62812052c0a5003514861a48b670a4215da5b4c32306421dfa5b3c0b5087a054a4a9c0e901d6254a5b2c0c305e92d8e09580ca96c310ec2274b1d816a2c72052c0a7014a048258ec4bb02562c725afc17d076d1a1635482ad0d090eee1fb8097054d0ee61dc835b07752d76018808896b70afc1784b5587ee2d525acc1bb023607822cacb210b2a12025abcb1703812d5604b81c096a70a04249849716a30c545a7c1150a91119e23380ee8707119c2404297822a0c5213ec299052e0e0c1ac827c969b0e64026825e95eb11b457a45ab825a16aa5a5c55b0add2d262638b229667131457444f989f206441188109021a2cca100c0cd04012d1e06a80d7003508061068200968b125424e84829687131c5a0c46f09052cfe22184ae87cb0f9414b4b3d825e2cee269823083670f940d94b39892e070226fc5370ae60d221acc4df06b1)) (q (ReplayFast.packedGroup 6 0xdf4149483f902a07ac321883f10822052108c387042121060bd807b0062127c02a8ad9007a2d743ee8b28907f20fc3214827904e060a41fc815104e0dec0c1482783de19140a68826907b0ab431c483583de1914413c3a1097207942f483dd0c65208628d81528abf049410783468a63157c298481d8a16207240dc02700ee2e3c0a34817893e125c241481580da186c388816702ea07b40f185e90c8a18cc22480ff82661902076c0ff01d91fa63f486428e231c443214811897a13c2405c1ef06091ede4fa87b7140100fe01f82f48dc312ec370473f809a057a0b7c8ed02de23e2047c08f0e7d1f3e25e81290f9d201e09488058456200e3ec84528ffb0f1c14547f587fe2a423f9c7f50fe51fe655a83ff156d1fd62018401136d1fce4d883ff135d1fb625d812b06911fa630d81c70c611f8e029861a8fc3186c02985e88f9f2d9c5bf822a880b12e42024749803e23ca278c12909e1137e09484de8e7f01a40dd473d825a137a38bc3a70e2d0ae64c58aeb0571137e26184df0571162e00b808880f718c40e4863680db01b403d858a8dc31aec1a4407b893e125c1bd89e100f61cf43a0823116320424370873f040a2dba39ec37b13c21cf439fc4330e911cf624f849708f2083c3e787dd0dc101ee1bd807a8e7710f4229407b880227e203bc07b000201da38cc04316151c4631b81cb0c35162e036837b1409101621e840508a616642c5457d84e227ea286c7190e2d10ae389871b04161c42101cb67087a146c3f0406d8fc601b41bf84030e7e1cea09dc04304b901b63f18403085604ec38b816f06fe100c1ae843300da09bc4de413b88060d6c38b816f02f226ec478850d04062c9c4e281a707862e442be855302762774144873b84de276a215c40313c61c5c0b7817913861cec215873c8fcb2c2414747dd81b2081239fc433093e125c3e7874903d61d04102820f01b21b82036c49700da1f3a101c35d06b6080a38cc3a10e311cf61ae835b11f62c9c0dc806d13b2271c0fb873d07461cfa39dc35d06b6125c47d8b27037201b44ec89c70f9e1f740fb81cb0e7502ce059800500f114364f1895507fe1c5c0bc88f1164e069c0dc89c5078606342868b908fc7277c21989fb07fe1d2423f89f68fc3165c22747cf8e921cf43e7820b16321d02101c1b902be00440cb406d893e080c10281b900da065a3eecb190c0a18d410686468faf042410247d182de26fa3e7c6e116de1d223e6c377114102be20e80ae82af2c140ab42178962085a00ec01d00f5101e26084068f93009c0a347c78056051a0b0c2d302c1084e11182128f830c745b4434586660d12224c4bb07b90b3622482cc845b0494116427f824e2cd209dc13b04fd03e621e80f88f6f09a44f9418d80be0f0c0c647b387120e2c25747b189fe050a0edc43d03b51ebe0c883d48f570afc3c5c0db06251dfe098834c8e3f239c13589a88e03250c1358aa48dfb00cc02a46e78dce09c41358a888dcf24cc131892a81e7044c08580f28d7f1afc34082ad0d450f1e1e382868d7f0ac415586828d73060402c456387220972294c0470241147e35c851f0ac609b4294451f8d72147c494826912591ae635f85630d7214a235fc51f124d1ae62b18275150d14a62948a8e8ac709c41398267154514a613a826b1515147e28f893d04ca24c228fc26f04c624d2280c15d02d2059c3d944b782520322166cb6501860b6c17942c7824a04a42f242618ac615420eac333066e1e2a0e8c3ef06d506b61408b53069e04240868315093e15220ccc0690331026e25484990821010604d86e70081058604f8810816300ac56b81468137026c3d880b0818f12dc37f40b98ab2165a058c04104d221d204dc2650083010419f83410e3d01061cd870102c2026c0d687af00821eac010817706e609840588147018e13fc28b854f017106b616382db0d7d058616785290d7d02e620e81d104a602e421f851e81370274130404189d62244275880509d62184423804106c60dcc04d81750a0205143bf8503111615fc56e889e813713ac020836507360dcc380809b005606b416782c70f5e0b543db886a81370cfc19e809b013e0b343d7404184c21ae44108161100a1bf4410817b00820cfc19e83730056211c0ba814709fe145c0ea8417083a1ebc166800d00ad098619f834104c11ede35f87b185be14a20eac1d510aa02740e8426190aa098440d47af867e0d04413826111251eae19f83410f6e09843d8414982ee0522280c33f068214020b0c17b02c11ea609d81a904fd1e9603481968eff0cf41a0806b050d1c7e3fc826110091c7609684c3045e2bac4c5470189ba1bf63f682690fd213ac13a87aa8dcf09a445846bf867e0d044158261112d15ee039828c8a6b11fc2bd44dd8a6a232c19d833f08620c0a003c4dd000d1aee58784528d73010c57b45a585ba0b1a275c33f068213aa1b4c3690599164619d833d0e021df418e877e8a830cf41a0853d80e20f3c1434535919614a619d833f05fd06ce04681b289c3164420444d989c21362289c5a50a690b1e21182c68a031f4413087c889d7010c12d44d785ca09b422944b78e0211f618d86fc87ab11dc06f82068753083c10686ba870b0dd429e421786660c941a28b0f089d084e2628ae6842300ec09c406180c2144a0d6c0e515ae052a0d5c47906a5) (ReplayFast.packedGroup 6 0x19c625e84b90ced101632e86710e0219dc305865b080a19ea38fc1c90c911c0635781c90572185200ac06d010e0052357c65903921aaa00ac49706960052338c64b0caa181c32486590d5e10f410788048c9f19c4327416382c61a8a338c67103921a5a052c0a50d5119762fe85f1039217aa1fcc43b0cb908463808ab282c7194c0e48674814b236433c401582c602940368165071206041d683eb010a129406083fb115205f41fc82890a320b045888141002a226412e871f042213fc5be84a991ee09ac4f943f980da0fac03f84a5018222a4373825d002a2c4416287fc814b07ac0524231833e08c40348109104102960b1806d026a01fc04284a511520e2425584a907f20ecc1b08acb08aa0bc412b829f0149142e21e880482c706040b142118aa6142c3d4826b120e084448047a9941a2a7c3d48a1a91332adc4fa8a1d07861f320b1c06d034a01b40b183eb0df20c0c207819f02820eb4373823b006a136c28c4737880611220b1c1630e6e0c0c3b68b4d0305058e181889902c6060c02686e691330fe418186e705360a2a3b4c4b10ed108ae25e822a88f712ac24f84a9092e060c0cf813f08f5224e53f83ff14f9222e445840307fe24fa445c93d080225223b3c4bb097a1d9a402c4bd10091abe0e48129024a1aba410c49f040a0f22108c1a90421201e25e8806902b0b0c178476d8eda205413a8269126520564a2826b154d1fe63fc840308022b123f4c12d024e04ac35947e3950629b4139892087930f240cd46e78dce24ec546826715411db649d8ab504da2a823a8c93b151a09cc55a474d86f60fd239bc37d07e91be61c8825882c7060c0f281628def1db437c820d0ea11156454845483f30c0c25282f503f2090458846c58d8a048c37b43f98956127c25484970f660fd41ae83f88b7b10f43a641638956127c254849702c5156e01a808889ef0024005809885cb011c12e41038876093408182e482c70e5c0b144d786020d2a1f3cb9908a50d1e258812301560f9a0fcc5bd05e9076e0a0813f16b101b60ed81ef00d9076e03681db03da2222065c8ff02e626fa064c389076901ee092820f068e1f640fc406d8bd21914065806d165e01ea036c0c900f610a403643e9887a113a05bc0b7087604a425e820f068e13c4299855b0b32135a064c0c900f6109c03640c98c0a076c1f481231112079432384b10c7602ac06483e70e6d01ee03d8642819302ac094820f06560d1c299853709de13dc06443e98266032a1f3c0b5087a222a036c3e907ce01b4449463982160bc22dec89905e5032e32285e903b6032c320888900f601b432185bd0b762c440f28633087a18e4214863a8c7304ac10b84270c8d136e2148b10819719143208497163217a40f58605025612ec19981db0fd20fac0f187e30c6218cc31a86390196087c05a80cd011a136a3f1c4970fc6042411840cb8c36032c31947e3893e08122cbc0b5113d12de055888a880b04ac21e84b906522c842b78599080903b65878450819303b4064447b872e0f241b544058742114a1fac389076507461f981d080f7076c1fd87e903d601ea1f8c349116e15ba0edc3ed03b6190a0fcc4b1089d076e3f181ef0bd2228432284b907420fdc31c833900da0fd41f88893107a1f8c1ef81e50c66087405a843d080a1cec2cb859f0a3613cc29c81db0c6e04a4214822b0c7607e423d84b70c6a191c30280d981b225ea2acc559104112de21e80b5098202ac40a84b6916f16645b040c185e20bb4060825c9153090411e82ec914307ac3f1c3ed0fc61c4202bc03100ad227e09580ab163e27f22acc43b0ab2165c229489985820c123f1c13307da17a43f1805900da0fd41da83f70d7e24f4242871783da1912242c3a10e2d115656582f288a311542428450912716f42dd836a85570aac31c485b85e6216c1764891956a2a341328aa083170c0c0c58304911b05d40b389028fa3027c058413b8276060a26cc4d90fa10f760a783dc83170afc0c547d193f2059c50844d982ea1f4207fc17902da05cc4e0406d81fe01b41d6840e80f3136403c488b9732113a07fc06d07da03fc444c61b0c6e071431840ff80da07b432283eb0bd218e43f180ff05562c74440c1e30c65023e0478b28819702d42778599019605e439d487d96562c7243ac051030521c609586288e6312ec398440587421012435c04305452196084831290c302dc4108ae301950ae6194820f0571216e05e82ca904302dc410431593de05cc49642c990b605e40ba88f481bb0c5418780dd0591216e4fc81731279215625d85209043093421d82e48a4304ac29044ed897e0d2214cc82109d9040e081829886db0e841b6484980f6190a420c8f513ce09cc4fc4745855a0ac43a2483f887a02d45684387860a0afc1814235870e08d241ac4bb1067032c40acacf089d04e61e087cc80db01b440a883f0272190a413c2b10c8104e60f5813886db12e41ee424f805e051a09cc841049e0d6c413807b07ee04ec0b2836d10661f2427f850b07fe01ec1fb883d0c72069c0b28139154520ce1ff807b07ee20f44b54139827220d2127c82703020d6c413807b07ee04ec1b6824e903b20cc27f424f80f60fdc31c8165103a093a423c01300a9093e0bd807b034e059412783a104a307bc322424f9556284c09cc251049e04e2413c8271083))) (q (q (ReplayFast.packedGroup 6 0x1c0518335066204742578151030f230c16888ce82a30dec1d98b0d087216841ee411d821e0d3a056c2cf00ba001c18280a3847e0cd419982fb0bb6028c1538255050610bc1b540a38bb608fc21781d0800f017408e8425066a108c20b8331066e08dc2f085e30da609e44998227044a088c0ae88250f461e7c3ce879b0e961d3c3ac815101460af40568187000d09e619a83330f22108c13c423788460b3c1988237060a1e6c49982799372042c1a74237859e0c1411b848f066a2c8c35a84270daa01ec09986c2846f02ac19a8b230c21047602e854907d60d7c468811d082e0cd4199827b0f1e17742ef82fb0f2a09bc13a839f073a08dc18b827910dd0c5e20b8b870f7209e61e0835904f108de1af88d1046e04762118417023909ee2118417023a0ff411bc26f04ea221c5c387c4823b0cd419b88ab10ba230c05182bd0aa2151c13c88d480bb0ce419a8337062e047425283f70ba6105c21188f105e20a6c08988a5117e216405182bd0aa2151c11b827b1072017441045d3894a22a41f782cf10b6095c2e9837f0a32003c26c45d38ba627dc0e8411d859e0cc42a482a7023a095412b84430ba627dc11f89dc8ba7003c02a87bc888708fc1bf8519001e277218bc3170ba504764998423083e0474178431793f20c5c21184a511520fbc1f9844306d527e61bf89f786f621e643c826f11910c5e252831711e1110e19981ad0b9d0b1616284430181225643c826311291ef643c82710f790c5e24f829b16ea0bc214ec115053a0c5a478c2ef05da046c25282a68c7323c4220863893e70bc4085834c93c7131c1a549df821a0d324eec28306d5276608d82f4852f0a84151849f052d0c461878311093e2d3a4ebc3350cfd11c6238847506d527561f585488cfb0cdc19c867c938f0cd434f43e7891e03f4082848707cd271617b83350d15226e44d82631105270e167830493830ccc4dfc3350d3526f619a83370d2926ee1fa83b3071a0a9a4dcc4a505360bd23e1c2710f8526c61c5844306d526a61348868934b09d43da496b8aca0cb21e2c0350a3108de19c833500ca0f1411b42e5853a0b924aac0430cb509e619c8335078209e2130c0e7056e098419642b7866a0cdc04f82b6926b13441a540d386f2034a026c04d126924f65bb834c926b0e6412e49338842107c257493182f60162496c17d1625132e2658ae8924f046c153491f88820bca48ec6e70eda243e01a8ad4920f020c07b4903922a296c1398a38872b0e5425746f98a320a4a35bc4d516311a765a681c107ee1be232fc13f0385194625c86b68c4f28d452882d7130d175e1b283b2808f097c023854887bb11b41ee869f0bae07b4339440d893e124c20643dd91fe11b42eb86730ca21a742fc84b903d6078c313865f07460f72270c4b9056213822ebc46d11fe10b434f82290d3a175c2fc84c102521ab4228853307461664313844f087a079432f4901929628a247fc49f0926104247ec3ab075a11a247bc04109b923c6266835091db0e341da48d982e61f22469c3c1172123461c48b9c9197039c07589808b5b16b44b044d9847a1362387c20b0e1d0dc61bc83708b8312ec2e0476789721d9a239c4730fb91f261bb87c8918f11b457f473f87321cfa27ec21f09f900fe021803e89b30e441b5416989b205a245dc26304de29d245bc49f094a0bd4450c113062505a64e78a5302d6281a07fc0ff02d1226648d817713ad1cf6389873d0e29223621a842d060905be0a0819e81ff03fc446816e86e30dd41b88a0487270dcc1bb83791539057e1c9815e8b1f0ff448d416982d2246444c88ee82d305a42c789b882d305dc0b48a08913305dc0b588fc8cf319e451a8899121919e633c889904c6243a33cc679122122661358271146520d641a887d9222294c1398a34906b20d41378275121920d648c8271147920164028919121e0994486480596da09b41398a328ffb269413888e88fd31fa4491891d04de247a3f4c7d904ea09cc53547d994de09c453e47a9949e245413a8a5a8ed3293c48a827114711c0601588e28d8b0ddc0a3467984ce29022d7c6790b5e28f41318a448cf328d4520826514a50bfe17382fe8b6319e436245138982144c2d846c58fd21b12228c4bd08a208ba276c12908762012270c4ed0742138235bc3a108111abe252839101821be2356c4c1045d16f621d85bc8b5f09a41378a328b47168c2d746798fd204a409286b68ccf064458a45258322067a100c27f0a4a08021f8c4bb07e118260fc867a8b2b0c942ca44518fb2114200ac06d002a06922ebc673039219422eac32b13a907e60fc860b041a199a2e0c4bd0ed107e6105820f0c11005600a81f8880b04a4091860a83f307ac036840503f2058a290c12d069110162028015802a103a23dc6af0cf510160f5806d010e079403680150baa101432e85c109b610f405a812b084e10cc23d8051106910160f2865d0bae101426d84030a41175e33b87010ca9148625d887d0a4117560f580a500da175c2ea87a903d619e404386ac8f53109c2198b108d5b185c15c86ac8e3f07243034235807608d232dc03100a9136e32d871f0cc5005600a806d03f307e40cf423b847e08ec14541f980d2125c4108109069d00563a68015060a01b40cf84db047a07e226dc141075a136a0fcc06902820eb40fc81131041) (ReplayFast.packedGroup 6 0xdc6037828686bf02d45b143598bce072c2f84331839619ba18bc7150e261b5c15c871a86231bdc18886f1041e1d6a188c2090e1d0b2e21182ca85d7110440a42e987260dc44f8836f13dd0a7e14f84030fe90a7e547840115390a764a58892838b2bcc32a81c50ced0a6e2628412852f0fb400a428d834a01a40cf41dd824e0c740ee427b898a2c6a12bc36506be0eca077c0cd041a03ba12ac3eb04ae0a9a0c6c62f039619ea083c1a90319041642b880d118a043c24d835110c6095441b81f702ba088c08b8225044e08843f780f501d21bb437586ef0dca04140ec812d098606a40f7822f020e1bca12ac86302ba088c113881f11462334426837702ce0514281857f0a6a231211fc33f167d08de1b2835f076d08ae04381a4840b1344208417182ba1eb40b687fa82a305c4229413d94de29ac1348a68823f050432f411d844e13441f684ae820b057411182250db6053c37541018202067c422815d1002059c44282270446207c43683c110261f32080c101172a088c3f24101908a20c4080885f044e088c39981f710a504060ae81a9106103f622c85a881bb04a42fd40a39196253407489568137026c19d83410d7e22d203dc33f0682061a02ec81d028d006609880f4800f0cd400383390cfe03740998151023e001c247833901fa0414243822b05f6006436087610eba017425b86f480bb037408f822b05f6054402e401981ba047c11582fb02a2006402ecb491646036c1028493062610e4173805c8033037408f822b05f60544003848f09160ce408080fd020a121c08e807b0ee21bec00c86cc80f7001c19c860d01ba047c17d8151000e123c19c80fd020a121c03d86c90ee6083c051407b891e122c19c810101fa0414243801900f61b3a00cc0190279047606e811f04560cc42638b710212016c1748817023908ae003867c82a3047c06e8007091e0ce407e8105090e0cdc17b82df05fa1dd4365883300a208dc0a88187871a096209ec773096e1dda08fc0dd023e061c4f1837f069a0d2c08484cd027a075621182dd0871061e19c800713ad04f618984930695047e00387bd10f21c6444a40dd800e0ce41998680800f03745a9800681bb270419a83370d2a04f400384c709a2047c22580dd092a061c21c82f703aa225443c82550765075617b82dd13e5061e247833501fa0414243837f06f6054402888330da104f600384d5098e047c22580dd091e0cd407e8105090e04f417b844f0872167c1bf837b0a72061c361883300a205420c3c0fd090e061c117840311a9061e24780fd090e0ff42008186827b001c24a88a901ba125c19a89f9127a0d34141810d015a17341b5411f823e001c19a833308ae1e4208fc007099a271a06ec007066a037408f84cd0d3e001c08f84c7099a075406e84d5027a2714268836506be0ecc19a867308460cd41158797047e1b52115c48f090e113c2cf853901fa08ac1178423066a01ec105827b08e62c0438486df03220724374427b866a1af43ab823f87420f9c46182d3119d04f6247833501fa121c19b87870ec61e1413d813c83ab001c08f84d1099a03740ea823e84f70cd419b820f04161c0c2e4875284831204596822a847f0d7c1b28337066a1e0c3c283b3074223220eac007023e108c24a89f2823f270406ec423000e125c249828105420a742a4400f93b20a9a003c333000e03744df4007823e0374003833305020c4414b824108460afc12a82e70bb207545a88475001e0a2a0eac3ef09b2003c4fb411f800e037419983370ef20cd43c0828106220b7414540dd800e0cd41a580dd05ee06b434540dd866a0cdc0d68694800f047c00380dd08960b3c26b40dd823e112c00382cf066a0cdc199878101ba0754382820508720dfc140828a840b1084211878a83ab0cdc199878d059e0cc419587a703aa0fac499823f0871075619b8333066a1e04245810101fa1e243c68281158e0c443aa8423041a10e40ea837f0af507562338b0281bb001c19a8333066e1e0423682cf05020374211831081bf037c23b8204823f001c08f81d5066e0ccc19a8781085e0b3c140828b078a0a4208fc1ad023d0476236811d095d00661078018823f26f4003c11f000e270211fc37b0815001e003823d821a0d3a11bc27104d621a20a8c1510f86220a0c3c803045d047e0c38007022a2bd40d6811f066224cc167823708720c144fc4237830e0a041508255047a001c08f8331126602541678441095e11d40078237051a196c3de423785020b9c1884187800e046c16784a507e60fbc14f82f305ea0904211818708b2003c11b4187894a001c08d829f05ea108c08a82cf15ea10e402ec37f04f5001e02e80071386117402e415184de2692003c1ad000d028e4198275100d006619583830ba9001e056805d059e001c00c854905460fbc1f5823d05ce028c0a8800f86fe1464007836a82a30bec3a68151030d028e1f783350666176c26c837f0515006611f8007015a0174167844301460b2c1738019054e074413dc37b046d028e1678007015a110c051427986f610e2056c3f304aa0a9a051c05d000e028c13c82a704aa02b213cc3eb05361d3411bc89b04de26a20c3c187110502b6056815184de21dc43f82d30fcd02b602e82a705d60b3c00380a3066a0cc405687a11106054425740ad80ba0a9c17580ad059e)) (q (ReplayFast.packedGroup 6 0x172e1bb889d029505a60b48278867f0df45894187867e29b201bc085006d011e02381868b930e943a345c789a22c6a2e2c2ab1275170e3a885c3128a09bc49545c384ea09c454b45c180d60d02041c083003516ee191869a864b0df4476422f8d5a08bc3b38798863311041928318804b039c01245b9949e16ec52d437185160a9c1b843e987d216e22d6c5ad14bd16fe39482b10e4d16ee1fe8a5c899f133c58c43e9874e0fa43b545b987d21c822dbca7b12d203944d6419392da03944d94159832605622d2c269148d14f640f80df0a79167e17385ae8b2318b435481c70cad07460e882a6890312040e043e9874a0e84391415982b20daa18bc7dd062d08ee25e83e8817312f405c41bd837a08ea0abc13f02ad15d6093857485d712ec4fe40bd817a0baa2c6c2db172d026604c80748af7170425a876e888f111c1db4241896209022b4c46705e108fe11f81108abf250c4ff817314b115464908a8304ea29e221cc1690871098e4488263151209a454b431986321c2a2a3c47303e515061ad8365087112a625489f48a6b09ac48d44eb89d62aa21e6c3cd022114c6139891a8a53272c51781771215148647782711399143e514890b04e2289a280c02d12dd0f6608d83d90381111e589844688a712e422942a980d60aa2275c26b128d11160f58848886f0de421b423f847e11141b544d78c1e19bc34682b90d25135626b84d489d304ac2f844dd936e269c13988ea89b314f414544af877614f212ec03b04b912b64f5897905ae27fa251c73710a912862438482827b04f445d8a7d04ca29c224cc10d1671123e08a810d01e911f6420847d11e609d44f7447d84de09c447c447180d20f3c5848b73050d11560198b36886f0b5c2514431807a21aa200cabb07fe2942187c471061d02ce24a84a50821009601284e909c602ca155c2ab0c810f2e22d83b703e60e2c0f0439180da070410288488273100409c436987ee1afa177c46705dd0d9e036841086830f2c14340c987d6032219fc92104ce29ca19ec34d0696042c5bd433b891e1152184c11f03850126024804500e9093625d873b159e0d7a0dcc1b9079108e62eb843884270ddc0a2403b80760e420b4c03b126504de01d87b2824300ec1094111807612ba03ac03b0241012e01d804b04b90016200807880070014001807481372b9456d403b8076026a03dc087109101e60b9839c807701e4088803b029a12b4250849906ce23dc21b8b5e80f310c4088405f83ee05a2020c369050d00ee19d833f0a1e203c01d804109ba1364415887b06f20444167847d094500ee02084dd026e044416f85a500f620ac3f888c1112e00ec0158239013e09344538541051220ec3ea805f01ce01e2126c07b112e0c2423e824d030213aa126c33f067a0d04392824d0e5511f60b3884e8083044402082df116209d4134847c808301040b5833b067e1404287c45d060514061b98111059e128c43d447d88fa1efa275c7bf04d622c226cc33b067e117c18144b78c32184418d861288fb13ac44b411988b60ee2088c4b7022211f408c859088fb0cec19e844108fa0c6418f870c88fb0cf419d84410e160c94383411982220cec19e811908fa1bfa08cc33b067a0ca4191877a8223044408c80f489af0c6418d869289ab1a2c19286a0896f128424c8482825304a43e7850b016a05341cd887510210ea61d486b104161aca1cbc129097a20fa0cbc09f05aa094a067c323019d012e025852880e301c41e7819686cf05341cb838f11ed0c2e04a801a819f033c18585310abd013e1b3838f071a013c00d440b88c60c6c279856b08150e5617b835102162d6a1c8c391072908ee11d8b5688e308ec238448f847626c2245c23b168d121e11d88fc83a308ec0e841578476055a240c23b160911d611d8b1088d308ec234447384762b22233c23b1595006e11d801a86d708ec1b543ef87c60fba162c3650589034e01780d287ef13341fb42eb85f20baa12ac4c30a4105c62808170825b025412a40dd825a037208ec33b0239110e17d8638800f001c3f543df800e212a1dac00710e50d8600387ba855f001c45c421d800e22ca103c007104507f6003880883f7001c3e941db800e22f20ecc0071159075e003888e8347001c457411f8476069c08f8b1682df131c5774169883a143c057413f82de16ea08fc5bf027e047c1b085d0827f0abc0b485bf027e05040de8569037616e425283df093e1744045811503b6081c0f584bf0b76171c09685c50b860ccc0d1821d027e05045328a1903ae282a0d1c1a308cd075e0fd81fd03ae07642c64361827e05042b441698b7e04fc0a0856902d2047c2e8416986c20d9c0b2813f076a05a2157c4430b9d047e22185bf023e0abc2e744678b8e171410485b6855f0abc2e54457865216aa1fbc2fd0695047e04b83f7023d110e2df81bd092e050409f823d0375068e0a0808703451106190832b064e1e4a051c0a312bd10be4b18a7b01ce265a0e2c1c5160d0cc634783310c490d661ac85fc884b2d2c2d3440b896a2c821c1c465025a0e0a204c1c903690fce1d282b115d90fbe26081c908110f9e2968af8849f0de412742639122098c1378aa6873f0de4251439d80420ddc44e814681df01cc07743938226042c07a42e387d60a8205cc43b05c602e4227412f825e03d21c1c20b0b29) (ReplayFast.packedGroup 6 0x13a409183010016109c1bf813f098e0d3c084810d0076063c263816f0222120a01dc2e708d2016c01d80ad022106a603681bf109106760858b70831f08f40e8417f80b201ba066c0cd03fd05c60af818282230d04148406380c60442024c063009105a6031816882d7018c12e404b80c6012a01dc063007501d60318074826f018c262846d026d059e5ad82bf114104e65598aaf158627fc09c8a5882bb08dc13c4003800628b451384371395031e06387c108821df4194877a82470b7c598411783321f92083c30b0c5103fe27083a105620c32071c3a101a9028616f819280c30184486854d122e237c16b802d048a150c28480a111dd018603089171216237c07484350c0a0dfc1e280f680c30dfc21a83c50349009e0b2805901fd00060fb837708fe0f0c10a85270a56154c282818f0002052a00ec02b01c5000e4d089710246267c4cb801d000626541e0817f11c200144c04003822e26441448002803b25f44c0897102ce045c4c88003132e26844b8828902722652001c123133e253c08389711342000c46c89808007141c271899715c225fc4b8802700c22654001801d09fe153c08b89910246267c1be899b04d6264c1c68b0d082e05740048b9e82bb048c4cf8b8b171a0b844cc8253057a0c844ce4123932e048c08b8991132e09a422a8992824709d44704117822e267c1378996822f11cc083410f904e190a083c6b911c104161f5804705c504060918405058d018e080806305be0412080c101044e088408381c50936043c082834f1015041e2098105020e045c22f8304822f12ac102410780c60df4080822704420f14039410182ba1fec080816b020e2142080c06302022e1c082410182e20404225815d029a0894110818303e5040608280630b6e1f2c087811701ea0694080417180c6088c0878117044205c422d884301ea1b8c08285b7034905c6082815d00c605345c3845d030618b2083c6b902e103c621e81de80e70694424406380e6018c28d407380e6043c08b882f00c62e543e580f10203122430240638a62018a039c101030a0574111810f022e089c110806300e603c40ce8605091206a439987350412219a080c1850202043c08b819f00c601cc0788605020e122624487de820f05741118227044206a408387350e66154c10484ff01a61ffa28dc4ab0936089c1108411109113b60438292896b0b9c5d044af8d22175c344866f09da17d224ec49d07e51226072884286930d243fe834904ea1842038cb0900e2037c257447384e2265a235c60f12ea007c47a40f98b12144428d80f88133026435f446988d2120a02fc37700bd0b0e00682c2872b1344566437185ee0e5218cc48901bb0d0c06e422f824e11ca100c11506e106860da822e82b312d418c4047871a011a0a0c14102b1049619480ef84fe08042b6818508d603bc0d04123824604942f8461191d209bc471460f804200ac472460d96aa0e641dd460993761afa2f1c16500b1173617d891e8827126c2558412814703dc05140eb81d61812233c467047d16ee19485ba8b9328b451181f7142d139e07482d7005a139a2dbc2df121d11d63a6837b084611d22d1c98905ae2962298c07303491436135891489d30dfc16f83c489930e34243c37b173910e60d381cc82ff05fc02c40ed8992131438840d581da1fb2027c11501aa013a051c0a30c09064e07b81930c0904461bd8111090e10e2065c0cb15e1129e0a68b54893b04341a843ef87de12fc39843ef8e5a12e439741c98392168c1f7423986f608e21cac2bf072a0d4424e8864891b289448481771391120608a848080df1f840378918890b14c451f4193890a254c0c94485933625940738a80861b123437042f584da29020ddc3ff0399032e0dd80ca853b0a74480423f847e0bd2053c6e71716240a037c50d090a1722020c0a700de0c34020405f8786017a06ec0dd09d1122606e867487f310f41fc4481823602a40484473824617ea024c13f08e601240f0431589120902040c08106290b0e00b82c30ad1022609f801b090202221c1c6350c8218dc1c18646891718fc320831b0c8d0d1e31d86050c66191c32283470bd10b1e16386b28903122c05443f3827e12020adc4bf07e50116022815a8817079402c43cb86f60f2a18cc3350815031e0638319094d13563a2864281d703ac2db442f8256173211fc495047d07e630481f90cd6082430c4099854a1cfc04c41b791be2634136898481d703ac217415b836e056a151c4d50545178624987d689330d2c24c834c8bbf003442345dd81220a9a2edc43d016a20ca12dc39f139d025e0f7805881271a74049809704b5113e0f681c48693268c4d7827311c906ee0b6816711e903ae07480eb12a1047e08f81ba85470a8c346431f824e0d22151c6a7063e1a6a0efc4bb089d02060bc817511e5008e011802d11b901f603e80810035057e2ed873e81330a8c150809502bd012602481df0131063618881f90319176e0f287f68bb30b244e78a5302ee2442185c2b10c550246048830a8baf19bc349820f0c1d01760d3805c8bab0e8c57644a78e1a0c7c383423f893a1294253823e8ba700b41c244a1898a12822e8c3270e39084e1a98ae50425162e006858a894304fc25045cf8c5e188c105862085530f0c2e5406780ce0aa21e6cb95079a06622e6c1270bc9)))) (q (q (q (ReplayFast.packedGroup 6 0xec405982970756004403180c0809704fc0608569050a004a012c3fb002229740b2804b00c227444ae87c90a0615fc1a984790a0e090c4c4805f059e009452c406194ba27441bb898907f60a2404d8a4a809700444c48a5d147227441bc83fb02ca1f1c1cf8503059e15fc0d580ae803f2ab402386b9153e09ac49b401385da0bc4089810b023627540254011803e0ec40b2806100220e7c1678013052e03b2008c061003e05941fd839f04260b3c23c801101d9018600f806f06ea060401183ad07620eac09f83fb016601844bb8385077a0dac04f8297085203b204fc01f1392274c4b7809d09ce272a037c18111f615f400f4061876204fc23a82db00c5007e00f8061134e0ec451f80b913e205941828303059e0b8416d8a93013e01bc1aa82530aae14245be406f80c2007c1d88a3f01720c1416d8a9306060b8416789f1030224bc0108165028e13fc2a78b8914cd007e1d88117052e01840c083ad0756059409f83fb0942163403782cf003e0ddc09785030afe0f5c1de812a825f051c3e3802111c5007e4f688f312e6276c4f4801f08fe03a404f83531032160a095c42906d5045e030818102ca0fec51d89cd121a0ddc01081470a0615fc1a9847f144d03b6250806f876201ba073c0210e01003e007830280c70eb41d8813f00c613145cb409b81361f1a030c2df00c1036e06d84b680c30ec403080e7121e0eb428c8009001610441d883eb0ac60a441e388b70601039e1d682d907620eac09f8b97098a11a2069c13f0512050418784d101b6034c25b40db8b761a8418e86a681b32cbc069c087091502e62688140816313ac55b403f807e196a057c3b104f2107c09f801100c61344057824300bf0ec41bd8b9704f2107c09f801100c613440b280b10056017c52b8a370d8a243c283895b09c614ec52a40b187620c144c4405f82ca00ac02f87b0815f0604405876880bf00ac0b28143076209e420f813f0022018c26883fb00be0c1452e405f86ee140c2bf854f013e09e420b816506a602bc05882bb0646017a057c2d300bf202c52c4011876209e4210841706f62e5c0b28497052e0fac1f680d303ca060418082e101b202e4287867902d6004406d805f049e03b427f8a4d01ce261a02fca3f143e28dc1bb805f015e28540fa83c881db093c13884ff1226237c073c54f032d036e29089ce81b316dc0d280f7068d034e1f583b1052e0dec5cb86af1486293c0c0850c811f0dec496406f82d20186268830480af1c4429281c48003123c1c98b45102e000402c80f7086610b4115813f15f607cc0f080610906023c2348057071e103403740618002016411580ed0fc20182047cb410799001e0038b808113001c27e4083800e124200ec00709f5000e00384f2800310d440b800109420a6a000cb490456034c07b816515f6038406c848f0006023c42481950002007431d4001800228fa00ec88d0b45004e4c782d714c1000e1158b4901a605f40bd80130c76000c26e888d05ae2b0a001c0f704562bec06c80e108f2059440b80d3091e05f40bd8013169218ec0018199077a0ba41ed85850a12051444684ac80070ba40df81a902be000c0db82d713a6172400e401382f605f42478afb0456036406980f702ca04fc070801301120004034819502aa020a000c1a9142a000c50f89cd000228ea044c48f04562bec51f8a9b134e18ec0d482d316122a4c46382ca80270e4c2168b490456003400b80130112036c1828a9881b7123c2198427045604fc57d80db06d6045c1cc81a91009036e1748b4908f20ef41ed85850a12051447989ef13d609b417f89e481a703dc21983c4817302e428089cc817300bc015898280af1c442d08888805312ec2f4812b016a00a402b856f0172191c57d8605113e10d431d40b9868a15d418d86050c7e036c0974057805210f405a84bb09de14742cc8b6302a605440f5861a805318dc05c863700ae191c299856f036a095401484c506cd015e02b863f0636262c2b780b98b3208ea02bc12b087a085c31d8057016a12ec09584770c6a082c26f84f104ea142a02bc2b90c0a036c18987ab056602e431e40298686190c42484d5094e128a003c029000e015c0d185b70769015e0d1821d03fa001c0ed838d01fa05941bd845907660f7c0a0839f098a0b3c1688220800f0abc00381a300ae09cc1da405789d200a2003c1df06c2001c0ed81a303b2117416d82e70601001e0bb81d70052010c0fe805702f6001c1ef820701ce155406941df8346077c5c383b483bf068c01484e90f69076e0eb8177834600a427483b504ca05dc35c82ae82ef099c1b040e785aa0ada03bc371092a0852014c00703f601dc01483350666076c10e82d703be08ca03bc1fb076a0dfc03b8007055e07dc5c2851906c207f4006826d034605dc0eb84b503b2087416980e7066a0ccc19685670a121f240ed41f7866a0ccc16782dd043a09840ec4077876a0dfc0fd8007043a039c102845b07660e341c781d7040e07dc2a284e500ed08160ed821d07f6116c1bf833506660814196832f059e0b4c23c8221972e0762102c37f0ac215942a78581040a0d4c0ec847903a908562498166840b0b4c15b41ff80760c120fbc339066e08d20efc53f01ce25aa0b9c173028d050614b8410822305040f94109834a064a02dc5b7069500ee4f182df08ba) (ReplayFast.packedGroup 6 0xa0401d86bf0161012e1bd845901720104069809b077204fc11b80e70b1a012c145829300e20214059853d09020742073c389071604841498b33105103960b784c7031e0a1a069c45901a60ee203ac45905be01d2071c95502e103861dc817e81b3180c31483290c5d02be1be80ae81af0a2415040d58b1e246201fc03f0c1501b641e8642807f1c7c30a401b8b5e147c04b82930036127c24b8483003601b4131851f01aa24c41dd84a5007e177c018811f032204cc09e808703f100fe2ef830506060a4c018803f01ae047a00dc51f15b2177c06a813f00b2006c018829281ab103c28f805901aa07ac052851f00b207ac32e81e509b6014406c86710bb50366115840481af0afc26c40d5888a0162069c19f011d032e0d28025039d02ce1bd83ed07b2132c002892d088e10540868b3b03e5023e059800500121ae43f0891b08be026c061808f07f6242c47788df172600ac46d82a90f4a2412061c005001202cc04f8b2f0556117c59e808f03e60c0c061812d164a0f2a059c6b9000a00243f08914811f0014004808f16aa027c05988ff023a0aaa047c4cb011d03262fe82b10bf5031e1ff8642818b22640bc817511f503065b08b0f068902f6261857a8037006c0aa81bc809f12e42ea40178226013a005c00b002d02e616f80c4816b00840b9402f805e039a03bc2f700ed01a611481a0809f035c0274017802e01a418440918d7e027a014c00904a2190400481e5005218ca02ac4bd09721d02012c4970461005615880e28027004c5c381088027004c35c829d081e190a009c28d170a0b745c380150d7200cc028813f010e103c14e893108aa01641778a79012200940098499020201542058a2b09b604a432e4091881e1afa02ac7650d8e21843af4015802a00cc1448054802b2e14123801500660a445c2810905b20a0c142813f08aa119a00ac0150212025c1814015827e2e14084803305fa02442ef84550bba0eec00a80a3834a028a02ac43100a902c607b80ea813f293c060845d013e0b6c05a80b1000a01d64878074816b027c05a82cf016202e422c804102ba0b2c09b83b8817302d416780b1001a2b5431340b5813e02c422f80b5071a0b9c12c8303072a0ee205ac0bd0162117c04f867905b20cfc0658624816302f44888a5305ea027c17380bd10fa0b6422e8300813f02f404f82df059e02c42ec80b88163027c16f804b0161027e04f8a4d130e0b4c528409f817a02d4065809f0bb102d605a8986818b116406340b5949a11740628a35016a294c063c04103fe150205ac0c5146a273c510841d017a24440a4837309fe1f442a780b5051229440b08a48818b090c060c0bd10fa012c33c40bd8bc62e1c05c82cf08ba0c044c386b9170e28d416a859f149902e612d8a34816b25640728a2881631ae433c40af871a018204cc02701321762050c4310df9027e1c78040804700bc011402d805a00ac3a4409b86c60d740304091834a00240514075847200ec182810880df124c1a7406380561f6a030c3b7000a0eca023c55f027100d64878289006a0df406480610a92011c2cd813f017a0242030c0c90541017e107845680970e34020c487000a03f2004c0410012012c32080291101012e38b8008808304cc004c71106ce13440048889081e01042d4860d0555010638884cb11110026388888909961c444448ae90e221344004839b0c8217a406a864480132224388827b0b8e103402c82c9062e0022012c1330d7d007e21e835f016a053c14c401386d21a12008c6150d5619dc2fe80b70d2d0026215873c800b0eb41d5802502ca00441d88297017200140a084c500120104009824901660fec144805f0d72012c12c80b106ee007c56d83c10b0a0e7428487c711cd012e35c8249016623fc09f83fb0096059c160836b077a0184561839d1285018606c80da80bf04fc2a4810505860242020c011001201044ff8025076205042628005075a0eac16e80d2808300240028013834a0282004c005075a0eac0088165059e04fc1fd800908520dac1de87cd13d6174c4bc400994060e7c54c40058762009414b83ab002202cc0208005020a018c009400582ca004401283b1017205042628041000a0eb41e2805f05020a8c004405f8c76021c1458281018e2a541cf89fe80130eb400283c5004a02cc1d88297002226cc54a82d500c62afa002c0250762050426984c50172001431d822b09ad001602080250762050426984c501720a5c1d68011000a0a3c2a4824b0011001618c816505020a8c002894304960a4a002c2a315660a8c4ff8ac312da26cc1bb800510360efc05580e50bf61654300400980220ec4012829701660104004805f07560b94148405f854e046c1794009808200941d88141098a02e41d683ab0022041414082a30422097c00486f880830eb40378519001a00241d88025017200441d5805f04b2018435c88d702820a5c1fd8165095202c41bb81470a0614542bf81cd15b6069c00f84f70136010403a80e1034a206c155896680eb0ec401280b909a604d403a81e50189026e037802502ca00441d880b9052e0eac02f82590d7212a4058837707f6018446b81470a0615fc56d801f075a146400583d7077a0a1c0a084d3098a23fc1cd878b16e612bc0d2838280df0eac02f825900221ae4373406180221ae448e405f804a)) (q (ReplayFast.packedGroup 6 0x62017c02f0a51018635582ad0d0d016e1948ab2803f019c207806700b6018400881c50b2204cc02c806b038e009c35185fd029a078c0408663089209cc00f406b8c56179c0e281330c5200442c881e30c3e0ac402e4067806e00441dc405b800a103c00481a5010e0164033813300120694144809900b6019c099810680b7016403381330592016c31480d90c062bf418e83dc80b7016c55c4067800a103c0e24061806e071409986530c3a00442c886550bd6018432481e3038901861d1824d02da128a02ec7ed0ade16640784011806e113c004822b00c2025c02e8011000a1f8a030c0090a4a07b401b842d03190176004822b03da00dc02e862b0c060d6422f8011006e006c3f980ab06620be4049405d88be004401381e71462006a008c1e7000a117400880590ed9004622e8a31006e0c9401b8027002100be0238179006100b61f082ad0ca1008e011802f0059016e20784010c55015609f84688097252c321404985621b72023c005008e1fa42748550808f06942078031124a031c4854041851617041494039886a2e12018c03900260a4c01c803100262cdc00d4039950a00e4207892313c228bc14e864300f206941e0828914ed00e63ec8922806f00142074035818a2daa00cc4c100aa1d0a00bc3a1074a18b2008c7f90c55003e1bb814a801b00142078293001e25544f3800d151e027c14f801102ca2a441b781a7125202d4281851503750046008809e801b00340d2801701c6003a00bc00f013e1cfc013829f0c550046315817513cd003e002801a801b0014548809f151e103c0634005800a1ae422d837b00c20e3400586e6800b1ae4008800d000a003c302800b03260a24023806d14f203a44d54005801600143f089350b890036006801708b60dec0308389071a0d9435c892d001e002c0d28085003214941f983d9037a127408a80a9098e07540fc81868033116c04d837b00c20e34005828d034a067c00686b903361b9c02d85e10699003600c801108b6069408c8165051a003c00b85b106f601841c683810d7224b404d813f0016021435f8091067611ac5078ab713ea24ec006803906ee017200cc01708b600140f9837b125a0f2c089800f026a0044030838b0166069414680850091005e22d837b00c20e240f581cf0771004622d837b125a004400b8b550196005c146845b06f624b40088005034a00d435c813f079600dc2a34017811e004600b811908b60dec4968b5500c20e241c686b90021005e007811903d6005c2d8845b06f624b45aa806107120e3435c809b027e002c0d2828d033e066c06f808501ae0a9c19d8115012a25ec05380db02c6193c05280bd0181005e22d837b0016277c4dd4011801e002c22280a300ce156c373400f88b60dec09f892d001e001459e81f3079602fc05d80f300fa030a007c45b06f601841c4838d06ca1ae449683b903d6123c07b8907054e0fcc00b807b00320242006c163014a0fc4327400b801a02e40258005099211641bd80410136095c1fa838f001e00441dd82930516002c143806b02ae11c40e1406b822a0434037831280231164025800506f6034c00880a50172132403589bb00e20a4a035c459009600140698011014a1a1404f401181a6012c002801100e601ec01f8849010a01ac3278459001a04fc1bd839b00ea01fc24089ba80eb034c0258005109201d4007845901362d0c416407f88f6197425880b70ab219b2039c0d300960014039407580fe02c2008c00f0096001409f837b08b2026c020800d0992004417b823f033a1502035c45900960014264837b027e003c02082f70a82026c006819d047d0046007804b000a0dec22c83f50136003405c84c9002204c459184930f16080407a401181720a4c145806b001e116404d8075050e05bc0258005013e01d4069839b0202114433682ad002101d6025800501720a4c22c84c906f626ec038c0950cb619e2007c45900960014007807100ea034c0524071808200340258005099211641c7813f06f60fd404d807080eb01d4007800d009600142648459060a026c09f837b0736034c072864f059a08fc06e84db023610f430486e081cb034c03a84bb073611640258005060a003c5bc859d0ae6212421a822b08f615d401f40d383d6012a03ac07506f61164025800507ea026c00684c9027e1a041818927047d01c603881c080eb116402580050992010409f800d01720a54145809b052601ac143818b04ee1afc1c7825706f60e6c06980e501ce01d423380850c81039e045808d07e6194a03ac39b0096001409f800d01720a54145827708b2132404d829300d60a1c0c5837b0d7e034c072866101ce01d4226859d0aba14b42d38af90f11039e21e85bd01ce1ce2072c0eb0dc20394093864309da1852075c13f087a0fe431980e7810a119a072c4bb089a1b842ce80fb07cd034e09f86a50d52191433284bf09da021430b8467063e109434c40b181720a4a007c09f00820e2c006804b000a132422c837b07ea003c35f40758096001425c84bb0d4501c608d823f06050036025800500ea0dec22c858d001a108c16d804b000a132409f828b052601fc0cf83cf01ca0c12016c02d12e5003616d845906f616340068071059605bc1c340718002162a006c2db06f611642c68071059600345cf829280e3012c00282910526) (ReplayFast.packedGroup 6 0x10c00d84e900661dfc01440138bc6000400186b903d605ec14986fd007a004c00e80338066027c05a81230efd004e37e803d0c0a004c00ec3910051004e04f80790b59000e2f1800103d608ac080801d08aa05ec04b86b900a20124001803b002606942748499067a028c04a803f0156029405e8861016e0212009c01d0092027c03081a509d201ca001c5e300020074024822b03d61ae40388093034a13a401c80030a4a004c05e80988093028401bc2890349007635c801580360046021865b0525000e04d80ab00b600fa000c01d0266000c00e8001006e02a40608009003e13e4301862f0c5201dc3104003803a000c02488710c520044267803701fe18b2008c0370022005431640498d6e007602c801d000218b40278075000e186c29285cf0061000600080490006180c020805d086a18942e884f500ae188202ec03b0c510126001803b086a07b40f1862d009218a40f680b303c6017405385970c3d01760f6862d03c6017430f40498dba012402e86d880bf020432580030106017c01d865880bf01ec02f40838c6208ac303820f00f6195c02781290105017e02f865280f707bc027405f8cae023432c80010c0e01ec25c804f03ca192421e84350c9a0e8402f408d8c62020432582b90456181a041c1e50c9102060f5804f803e013a03fc4e9034901ce5158a5908fe002a035c1b303620f8c0404065801207bc032405380a6000a032c0b90c6619141b685e880bf1aec175404180d60102027c05900950106016807500b202bc03f888b123100b602c801d8022012a003c44b0081000e016801d0076180400185f1018e001c2fc80cf0bc900b600e804f0bea00b400385f905660ad422185f6803b01cc001805f014617a42fd802d018e040400e85e5085a149430080ef0bdd017e2fd802d000617c406385e500e6017c2168600809f000c2f8801d018e179421a8601041e013c2fd80c5009e17ec21a86010006031c08085e90bca028c29285ef00e60492027c3f7005b17fc00185f1005a180421a85f5007617ec06385e50bd20bac2bb85390ad6148c00385f90122013c2f78667081217aa027c20901a206140cf402d818e17942f8820f000e17e423185ff0202007412040038bd2000c01680070bf217d402786010122031c21780650bde13e40f185eb0bda087c1f181ed016217fa032c04f0c02001c2fc8463018e1794217820d0b29013e06385e5012200ec21685fb0bfe0bac2b781eb0b32179c05681e30bd9007600385f9018e179418e83230bf600ec3004003803a02fc3008003005b04cc2fd40038bd2007400385f908c6031c04884bf068613e42f583e3043e179403981dd0ad615c4001858702b6179c0f885ff087a07942f6401d826617ec2f780c70bca10d43008091068601cc03b40078bd2001c0398007012206b415685f2800f02440168601096600742f583e3060e031c2f285b30b6a020c2fd804f0be20404051820f045a101c0e485370a5e0f4c1e8852d0a22148c0d685f3011a06cc1f2818500ca0f5413e85ef08c2001c20c80cc809f02440f681eb0bfe078c2f3804f01f217b2041c02d0c02031c2f2809100ee037c2f7407784fe15b42bc832908ca0834581402d818e179401d822f0bf611b4048801d0bd60f8c2168afd0bfe028c270401d803a180401d85fb08da031c2f2842d15fa17c421a87af0bea0c142f7832704122a0200ec091019217ec0d685f307c2032c06385e5003a00b40f685f1041e144c1d281ef0bcd00b606485fb035a17cc06385e5012217fc01685930a7208b409985f0803b024406485fb035a17cc1f080cb0966034c2ff80770bee035421d821b08ca020c00e854b0aba040a03bc5ff019217ec06385e500ee17d419581330f5e17c408083a90185034e06485fb035a133400880d305f60d44162810b021a055c2e6835b075e013409d40d3819217ec0f685f1043202440d685f307c212cc2fb81e90bda10fc069801d08ca03563d785ee81a715742d340cb81220ab456985f281930d0c03980c7085e17943d781250bdd031e11585e8818b01cc2d540c3862a062205fc46f15f902c621e8158815b10f41d1845280ab00240584041874e02fa01dc42d16e204344f1803b02de131c21a84330906015402080ad060101e603c80b8801b003414f8a3d00f3100c03c404b813e001441a80c309d2012c06a81a50171012e0028835018613a404f827512c226340d2804b01ee2e4a061c0050f510306054809e8093012401b40bf802e00da05ec7f90b7100de01b862a817700dc06340b9806e190a02bc03700ad02d601b810e807f00dc01f40b3806e0fba058c03701c102be01b83e8815700dc23d40a9806e041a034c03700d1029e01b85be814b00dc32740a3806e197204dc03702c5026601b8310812b00dc0524093806e1afa048c0370bf9023e01b8668810b00dc3af4081806e1a0a03fc0370ced01f601b86a880f700dc32a404b806e06940254061806e024401d806080f30ff40054075806e0ee2039c037019101c601b809080df180c01b86150396182a030c03700c1002e005800514c5002e037800b090901be005806f14c601b448d406f94ba027c22f80af148e002c29a406d84ea027a005ca5d0d72298c04f800b08aa1692005ca3f0016298c137809e80d7188c02985f080cf069c0dd401987f6))) (q (q (ReplayFast.packedGroup 4 0x1304044401980260004002802f004e067c0d28087051a06e40fc800b008200040028027033e06140d28087007610b421984270b6201a429785110222053402f873f035e01ac04582a68003002c000400d80a60002005c0050036004c005800d129209bc49f400d8016006c1398271000a2af2005c0050032004c00d892f004205940a185030a2a0034005401b8062004c0b28019004600140f7839f059e0d2400d85c305aa0c04173893904de2502018c023006600140b28271135e10dc018403384e6008a018c2711571008e00281650026006401186c50a0614540188a3d001b00640b280130036003421c817080630594009801900461b14281851500320594009804b0036019c0b84019806200e400c84e9006500e60188039007a004c0028919030605340f281a500c900e601c803d89d200c40098047051200f201cc1a5007d00c6002801909d200c45628031003213a413a8ab6806300640218005007200c2021c01902ca00840a185030afe01b4144827509d2234c5564019800a004c0c1814d03ca07bc0f581a5017200642f48645040618ca01fc0790176027a01ec01311ce250c0318936807313a400289b51582018c1448ab08067004c4a340298026012a00ec0b90bd21914319863707420e5a009c0030d722b64009865b16ba) (ReplayFast.packedGroup 3 0x1c00b807c801700340054001800a00440c180010b861db400d804d006e004a000c01100fe0002008c0150022115400c4011802a0044131401580fe005200fc1ef0059006e0d381708003000423e401980021eda009c2a500bd003e00088ee801723e4000c00b000200240144001834a021c000800b00260014013802f001e007c29280190266078c51883bb0026024c2ec4019808201bc0e58209011d003e0008005004e067c0d2800b001e04cc0f18a31008a01c41dd8025054d003e0008013000a1234013814d006a067c0c2800b008200640fa852500be1cfc0db802b013a003c27f851703a60d5c20c841b0b96)) (q (ReplayFast.packedGroup 1 0x3c001800c800f000c02c400180020152002c0010011000e0028001005207940f78065029a21d400e4001800e000400f80750006002a003c01f0002) (ReplayFast.packedGroup 0 0xc0f581ed0001000e0018005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16004 : (runProg 6 (evenMask 217) (s16004,get4 s16004 0) p16004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110 h118 h122
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6194 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1471,(R (R Z7284 u44 44) u82 82),Z1471,Z1471⟩,Z2875,(R (R (R Z4750 u8 8) u72 72) u76 76)⟩,⟨⟨Z290,Z6558,Z290,Z290⟩,⟨(R u102 Z1899 102),(R (R (R Z7723 u44 44) u94 94) u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3200 u58 58),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R u15 Z734 15),(R Z6774 u44 44),(R u15 Z734 15),(R u15 Z734 15)⟩,(R (R Z2292 u76 76) u100 100),Z3489,Z5177⟩,⟨⟨(R u92 Z1016 92),(R (R (R Z7084 u74 74) u88 88) u94 94),(R u92 Z1016 92),(R u92 Z1016 92)⟩,Z2594,Z3814,Z5853⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6260,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7494 u88 88) u89 89) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u122 (R u113 Z2943 113) 122),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u1 Z423 1),(R Z6602 u104 104),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z2024 u104 104),(R (R Z7777 u44 44) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3255 127),(R (R Z4897 u8 8) u72 72)⟩,⟨⟨(R u79 Z757 79),(R (R Z6834 u44 44) u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2355,Z3579,Z5265⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z7126 u74 74) u94 94) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,(R u36 Z2664 36),Z3866,Z5915⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6350 u88 88) u89 89),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7532 u88 88) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3050 127),(R (R (R Z4795 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 Z556 79),(R Z6656 u44 44),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2112,(R (R Z7843 u44 44) u110 110),Z2112,Z2112⟩,(R u63 Z3273 63),(R Z5004 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6871,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u127 (R u79 Z2447 79) 127),Z3639,(R Z5370 u22 22)⟩,⟨⟨(R Z1180 u88 88),(R Z7185 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2706 49),(R (R Z3992 u8 8) u72 72),Z6018⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6500 u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1817,(R (R (R Z7562 u88 88) u110 110) u118 118),Z1817,Z1817⟩,(R u63 Z3125 63),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z6737 u74 74) u94 94),Z671,Z671⟩,Z2189,Z3375,(R Z5085 u22 22)⟩,⟨⟨Z967,(R Z6956 u88 88),Z967,Z967⟩,(R u113 Z2529 113),Z3742,Z5730⟩,⟨⟨(R Z1393 u89 89),(R (R Z7245 u82 82) u94 94),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u63 Z2814 63),Z4701,(R (R Z6118 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6207 u82 82) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1503,(R Z7317 u88 88),Z1503,Z1503⟩,Z2884,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R Z294 u72 72),Z6570,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u102 Z1957 102),(R Z7736 u44 44),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 Z3237 63),(R (R Z4883 u8 8) u72 72)⟩,⟨⟨(R u79 Z742 79),(R (R Z6793 u88 88) u89 89),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2300,Z3496,Z5184⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z7090 u44 44) u74 74) u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u113 Z2621 113),Z3826,Z5857⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6274 u44 44),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1606,(R (R (R Z7515 u88 88) u94 94) u104 104),Z1606,Z1606⟩,(R u122 (R u90 Z3001 90) 122),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6618,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z2029,(R (R Z7789 u44 44) u118 118),Z2029,Z2029⟩,(R u127 Z3260 127),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z6841 u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2364,Z3601,Z5295⟩,⟨⟨Z1130,(R (R Z7140 u44 44) u74 74),Z1130,Z1130⟩,Z2669,Z3880,Z5943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6374 u88 88) u104 104),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u102 Z1756 102),(R (R Z7539 u88 88) u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u127 Z3063 127),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6679 u44 44),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z2133,(R u127 Z3294 127),(R Z5029 u76 76)⟩,⟨⟨(R Z888 u26 26),(R Z6881 u118 118),(R Z888 u26 26),(R Z888 u26 26)⟩,(R Z2479 u44 44),Z3668,(R Z5416 u22 22)⟩,⟨⟨Z1191,(R (R (R Z7202 u82 82) u88 88) u89 89),Z1191,Z1191⟩,(R u113 Z2739 113),(R (R Z4008 u8 8) u72 72),Z6040⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6535,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u36 Z1824 36),(R Z7688 u94 94),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 Z3151 127),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z690,(R Z6745 u74 74),Z690,Z690⟩,Z2218,Z3418,Z5097⟩,⟨⟨Z973,(R (R Z7018 u104 104) u110 110),Z973,Z973⟩,(R u113 Z2534 113),Z3756,Z5749⟩,⟨⟨(R u92 Z1429 92),(R Z7251 u82 82),(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u127 Z2837 127),(R (R (R (R Z4735 u8 8) u22 22) u72 72) u76 76),(R Z6136 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6218 u82 82) u110 110),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z7380 u104 104),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u79 Z341 79),(R Z6576 u104 104),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z7752 u104 104) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u63 Z3247 63),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u79 Z746 79),(R (R Z6799 u88 88) u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2343 u110 110),Z3536,(R Z5196 u22 22)⟩,⟨⟨Z1051,(R (R Z7118 u74 74) u94 94),Z1051,Z1051⟩,(R u113 Z2632 113),Z3831,Z5864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6310,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z7520 u88 88) u94 94) u118 118),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u122 (R u90 Z3007 90) 122),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z483 u26 26),(R (R Z6636 u44 44) u104 104),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u36 Z2047 36),(R Z7809 u44 44),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3265 63),(R Z4909 u76 76)⟩,⟨⟨(R u79 Z788 79),(R Z6849 u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2401,Z3615,Z5310⟩,⟨⟨Z1151,(R (R (R Z7156 u74 74) u104 104) u118 118),Z1151,Z1151⟩,Z2691,Z3886,Z5968⟩⟩,⟨⟨⟨Z141,(R Z6390 u88 88),Z141,Z141⟩,⟨(R u36 Z1772 36),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R Z4808 u8 8) u72 72)⟩,⟨⟨(R u15 Z634 15),(R (R Z6694 u110 110) u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2141,(R u127 Z3298 127),(R Z5048 u76 76)⟩,⟨⟨Z934,(R (R Z6894 u74 74) u104 104),Z934,Z934⟩,(R Z2505 u104 104),Z3701,Z5660⟩,⟨⟨(R Z1259 u26 26),(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2755,(R (R Z4038 u8 8) u72 72),Z6068⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6542 u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u36 Z1831 36),(R (R Z7698 u94 94) u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z3162 127),(R (R Z4853 u8 8) u72 72)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z6753 u82 82) u94 94),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2238,Z3437,Z5135⟩,⟨⟨Z980,(R (R (R Z7042 u74 74) u82 82) u94 94),Z980,Z980⟩,(R u49 Z2544 49),Z3761,Z5821⟩,⟨⟨(R u92 Z1438 92),(R (R Z7255 u82 82) u118 118),(R u92 Z1438 92),(R u92 Z1438 92)⟩,(R u127 Z2847 127),(R (R (R Z4740 u8 8) u72 72) u76 76),(R (R Z6152 u44 44) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6242 u89 89),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7437 u94 94) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2927 49),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R Z349 u72 72),Z6590,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z2002,(R (R Z7761 u44 44) u118 118),Z2002,Z2002⟩,(R u127 Z3251 127),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z6803 u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2349,Z3557,(R Z5206 u22 22)⟩,⟨⟨Z1074,(R (R Z7122 u74 74) u94 94),Z1074,Z1074⟩,(R u113 Z2636 113),Z3860,Z5869⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6331 u44 44),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7526 u44 44) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u122 Z3012 122),(R (R (R Z4791 u8 8) u22 22) u72 72)⟩,⟨⟨(R u15 Z531 15),(R Z6643 u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2107,(R (R Z7827 u104 104) u110 110),Z2107,Z2107⟩,(R u63 Z3269 63),(R Z4925 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6863 u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u63 (R u15 Z2421 15) 63),Z3619,(R Z5348 u22 22)⟩,⟨⟨Z1168,(R (R Z7174 u82 82) u88 88),Z1168,Z1168⟩,(R Z2698 u100 100),(R (R Z3982 u8 8) u72 72),Z5999⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z6431 u44 44) u89 89),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1812 u100 100),(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u122 Z3111 122),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z6714 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2164,Z3321,Z5060⟩,⟨⟨Z961,(R (R Z6952 u88 88) u104 104),Z961,Z961⟩,(R u49 Z2524 49),Z3716,Z5700⟩,⟨⟨Z1356,(R (R (R Z7225 u82 82) u89 89) u118 118),Z1356,Z1356⟩,(R (R Z2777 u22 22) u38 38),Z4658,(R (R Z6102 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z6551 u44 44),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1892 u38 38),(R (R (R Z7713 u44 44) u94 94) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3177,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R Z6761 u82 82),(R (R (R Z723 u74 74) u94 94) u110 110),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,Z2271,Z3458,Z5145⟩,⟨⟨Z989,(R (R (R Z7048 u44 44) u74 74) u82 82),Z989,Z989⟩,(R u49 Z2551 49),Z3773,Z5839⟩,⟨⟨Z1454,(R (R Z7275 u82 82) u104 104),Z1454,Z1454⟩,Z2855,(R (R (R Z4746 u8 8) u72 72) u76 76),(R Z6172 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6198 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R (R Z7285 u44 44) u82 82) u118 118),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2878,(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u102 Z291 102),Z6559,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u102 Z1900 102),(R (R Z7724 u44 44) u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R Z4880 u8 8) u72 72)⟩,⟨⟨(R u15 Z735 15),Z6776,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R Z2293 u76 76) u100 100),Z3491,Z5178⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z7085 u74 74) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u49 Z2597 49),Z3816,Z5854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6267 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7497 u88 88) u89 89) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u122 (R u113 Z2946 113) 122),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u1 Z426 1),(R Z6610 u44 44),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z2025 u104 104),(R Z7779 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3256 127),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨(R u15 Z759 15),(R Z6836 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2358,Z3589,Z5266⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z7130 u74 74) u104 104),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2665,Z3874,Z5931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6358 u88 88) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1712,(R (R Z7534 u44 44) u88 88),Z1712,Z1712⟩,(R u127 Z3056 127),(R (R (R Z4796 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 Z557 79),Z6663,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2113,(R (R (R Z7844 u44 44) u110 110) u118 118),Z2113,Z2113⟩,(R u63 Z3274 63),(R Z5007 u76 76)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z6874 u44 44) u110 110),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2454,Z3641,(R Z5371 u22 22)⟩,⟨⟨Z1181,(R (R Z7186 u82 82) u118 118),Z1181,Z1181⟩,(R u49 Z2707 49),(R (R Z3998 u8 8) u72 72),Z6019⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6514 u44 44) u94 94),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u36 Z1819 36),(R (R Z7564 u88 88) u118 118),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u63 Z3127 63),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z683,(R Z6738 u74 74),Z683,Z683⟩,(R Z2212 u44 44),Z3378,(R Z5086 u22 22)⟩,⟨⟨Z969,(R (R Z6985 u94 94) u104 104),Z969,Z969⟩,(R u113 Z2530 113),Z3745,Z5738⟩,⟨⟨(R u92 (R u90 Z1421 90) 92),(R (R (R Z7246 u82 82) u94 94) u118 118),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,(R u63 Z2815 63),Z4703,(R (R Z6126 u74 74) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6210 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1504,(R (R Z7346 u94 94) u104 104),Z1504,Z1504⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z300,Z6572,Z300,Z300⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z7738,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u63 Z3239 63),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R u79 Z743 79),(R (R Z6795 u88 88) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2318,Z3498,Z5186⟩,⟨⟨(R Z1045 u22 22),(R (R (R Z7091 u74 74) u88 88) u110 110),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u113 Z2622 113),Z3828,Z5858⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6276 u44 44),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1629 u28 28),(R (R (R Z7517 u44 44) u88 88) u94 94),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u122 Z3002 122),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z472,Z6619,Z472,Z472⟩,⟨(R u36 Z2035 36),(R Z7794 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3261 127),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z6843 u44 44),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2367,Z3602,Z5298⟩,⟨⟨Z1141,(R (R (R Z7153 u44 44) u74 74) u104 104),Z1141,Z1141⟩,Z2680,Z3881,(R Z5960 u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6375 u88 88) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1762 u100 100),(R (R Z7541 u44 44) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3071,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z6680 u44 44),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z2134,(R u127 Z3295 127),(R Z5030 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6884 u74 74) u82 82),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R (R Z2501 u104 104) u110 110),Z3684,Z5501⟩,⟨⟨Z1200,(R (R (R Z7204 u82 82) u88 88) u94 94),Z1200,Z1200⟩,(R u113 Z2743 113),(R (R Z4018 u8 8) u72 72),(R Z6046 u88 88)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u36 Z1825 36),(R (R Z7690 u94 94) u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u127 Z3152 127),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z691,(R (R Z6746 u74 74) u118 118),Z691,Z691⟩,Z2223,Z3420,Z5115⟩,⟨⟨Z974,(R Z7019 u104 104),Z974,Z974⟩,(R u113 Z2540 113),Z3758,Z5750⟩,⟨⟨(R u92 (R u90 Z1431 90) 92),(R (R Z7252 u44 44) u82 82),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,(R u127 Z2840 127),(R (R (R Z4736 u8 8) u72 72) u76 76),(R (R Z6143 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6222 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z7395 u118 118),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R (R Z2910 u88 88) u104 104),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u79 Z343 79),Z6580,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z7757 u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u127 Z3248 127),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z6800 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R Z2344 u110 110),Z3543,(R Z5197 u22 22)⟩,⟨⟨Z1053,(R (R Z7119 u74 74) u94 94),Z1053,Z1053⟩,(R u113 Z2633 113),Z3832,Z5865⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7522 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u122 (R u90 Z3009 90) 122),(R (R (R Z4786 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z484 u26 26),(R (R Z6639 u104 104) u110 110),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2083,(R (R (R Z7823 u44 44) u104 104) u110 110),Z2083,Z2083⟩,(R u63 Z3266 63),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z794 79),(R Z6851 u44 44),(R u79 Z794 79),(R u79 Z794 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3616,(R Z5315 u22 22)⟩,⟨⟨Z1153,(R (R (R Z7163 u44 44) u74 74) u110 110),Z1153,Z1153⟩,(R Z2694 u100 100),(R (R (R Z3973 u8 8) u72 72) u76 76),(R Z5974 u88 88)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z6410 u89 89),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1791,(R (R Z7549 u88 88) u104 104),Z1791,Z1791⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z643,(R Z6702 u118 118),Z643,Z643⟩,Z2143,(R u127 Z3299 127),(R Z5049 u76 76)⟩,⟨⟨Z940,(R (R Z6896 u44 44) u74 74),Z940,Z940⟩,(R u49 Z2510 49),Z3703,Z5693⟩,⟨⟨(R Z1260 u26 26),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2764,(R (R Z4040 u8 8) u72 72),(R Z6075 u104 104)⟩⟩,⟨⟨⟨Z247,(R Z6543 u104 104),Z247,Z247⟩,⟨(R u36 Z1834 36),(R (R Z7700 u44 44) u94 94),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3163 127),(R (R Z4854 u8 8) u72 72)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z6754 u82 82),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z2240,Z3446,Z5136⟩,⟨⟨Z982,(R (R Z7043 u74 74) u82 82),Z982,Z982⟩,(R u49 Z2545 49),Z3762,Z5822⟩,⟨⟨(R u92 (R Z1445 u76 76) 92),(R (R Z7260 u44 44) u82 82),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,(R u127 Z2849 127),(R (R (R Z4743 u8 8) u72 72) u76 76),(R Z6158 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6244 u89 89),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7456 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2930 49),(R (R (R Z4768 u8 8) u22 22) u72 72)⟩,⟨⟨Z406,Z6591,Z406,Z406⟩,⟨Z2015,(R (R Z7764 u110 110) u118 118),Z2015,Z2015⟩,(R u127 Z3252 127),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R Z6804 u88 88) u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2351,Z3572,(R Z5207 u22 22)⟩,⟨⟨Z1075,(R (R (R Z7123 u44 44) u74 74) u94 94),Z1075,Z1075⟩,Z2647,Z3861,(R Z5883 u74 74)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6332 u44 44),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7527 u88 88) u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3024 63),(R (R (R Z4792 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 Z550 79),(R (R Z6646 u104 104) u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2108,(R (R (R Z7828 u104 104) u110 110) u118 118),Z2108,Z2108⟩,(R u63 Z3270 63),(R Z4991 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6864 u44 44) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u127 (R u79 Z2437 79) 127),Z3620,(R Z5352 u22 22)⟩,⟨⟨(R Z1176 u88 88),(R (R Z7177 u82 82) u94 94),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2699 u100 100),(R (R (R Z3986 u8 8) u22 22) u72 72),(R Z6003 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z6434 u89 89) u110 110),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R Z1813 u100 100),(R (R Z7558 u44 44) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u122 (R u92 Z3112 92) 122),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u79 Z648 79),(R Z6717 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u122 Z2165 122),Z3323,Z5061⟩,⟨⟨Z964,(R Z6953 u88 88),Z964,Z964⟩,(R u113 Z2525 113),Z3719,Z5706⟩,⟨⟨(R Z1364 u28 28),(R (R Z7238 u82 82) u94 94),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2778 u22 22) u38 38),Z4694,(R Z6106 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R Z6552 u44 44),(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R Z1893 u38 38),(R (R (R Z7714 u94 94) u104 104) u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3186,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u15 Z728 15),(R (R Z6762 u82 82) u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2274,Z3463,Z5170⟩,⟨⟨(R u92 Z1004 92),(R (R (R Z7049 u74 74) u82 82) u110 110),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R u122 (R u113 Z2569 113) 122),Z3794,Z5843⟩,⟨⟨Z1464,(R (R (R Z7276 u82 82) u104 104) u118 118),Z1464,Z1464⟩,Z2859,(R (R (R Z4747 u8 8) u72 72) u76 76),(R (R Z6178 u82 82) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6200 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z7290 u82 82) u118 118),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2880,(R (R (R Z4752 u8 8) u22 22) u72 72)⟩,⟨⟨(R u102 Z292 102),(R Z6562 u118 118),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u102 Z1901 102),(R (R Z7730 u94 94) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3233 63),(R (R Z4881 u8 8) u72 72)⟩,⟨⟨(R u15 Z737 15),(R Z6779 u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,(R (R Z2294 u76 76) u100 100),Z3493,Z5179⟩,⟨⟨Z1023,(R (R Z7086 u74 74) u88 88),Z1023,Z1023⟩,(R u49 Z2598 49),Z3817,Z5855⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6270,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7498 u88 88) u89 89),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u122 (R u90 Z2995 90) 122),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z6611 u44 44),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z2027 u104 104),(R (R Z7787 u44 44) u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3257 127),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u15 Z761 15),(R (R Z6837 u94 94) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2360,Z3596,Z5287⟩,⟨⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R Z7134 u74 74),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,(R u36 Z2666 36),Z3875,(R Z5935 u44 44)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6362 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1737 u38 38),(R Z7536 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z3061 127),(R (R (R Z4797 u8 8) u22 22) u72 72)⟩,⟨⟨(R Z562 u76 76),(R (R Z6674 u44 44) u110 110),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2121,(R (R Z7846 u44 44) u118 118),Z2121,Z2121⟩,(R u127 Z3292 127),(R Z5008 u76 76)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z6875 u44 44),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,(R Z2477 u44 44),Z3651,(R Z5393 u22 22)⟩,⟨⟨Z1187,(R (R Z7191 u82 82) u94 94),Z1187,Z1187⟩,(R u49 Z2719 49),(R (R Z4002 u8 8) u72 72),(R Z6023 u118 118)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6518 u94 94) u110 110),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u36 Z1821 36),(R (R (R Z7581 u89 89) u94 94) u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z3128 63),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z688,(R (R Z6741 u74 74) u104 104),Z688,Z688⟩,(R Z2214 u44 44),Z3380,Z5090⟩,⟨⟨Z970,(R (R Z6987 u44 44) u94 94),Z970,Z970⟩,(R u113 Z2531 113),Z3746,Z5740⟩,⟨⟨(R u92 (R u90 Z1422 90) 92),(R Z7248 u82 82),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,(R u63 Z2826 63),(R (R (R Z4733 u8 8) u72 72) u76 76),(R Z6130 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6214 u44 44) u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1510,(R Z7365 u44 44),Z1510,Z1510⟩,(R (R Z2907 u88 88) u118 118),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R u15 Z320 15),(R Z6574 u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z7749 u44 44) u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u63 Z3241 63),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z6796 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2339,Z3517,Z5189⟩,⟨⟨(R Z1046 u22 22),(R (R Z7092 u74 74) u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2623 113),Z3829,Z5859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6278 u110 110),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1630,(R (R (R Z7518 u88 88) u94 94) u110 110),Z1630,Z1630⟩,(R u122 (R u90 Z3004 90) 122),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z474,(R Z6631 u104 104),Z474,Z474⟩,⟨(R u36 Z2036 36),(R (R Z7798 u44 44) u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3262 127),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R u15 Z768 15),Z6845,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2370 u38 38),Z3613,Z5307⟩,⟨⟨Z1142,(R (R (R Z7154 u74 74) u104 104) u110 110),Z1142,Z1142⟩,Z2686,Z3884,(R Z5962 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6382 u44 44) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u36 Z1770 36),(R (R Z7546 u88 88) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z3092 u44 44) u58 58),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u15 Z621 15),(R (R Z6682 u44 44) u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2135,(R u127 Z3296 127),(R Z5034 u76 76)⟩,⟨⟨Z917,(R (R Z6887 u74 74) u88 88),Z917,Z917⟩,(R (R Z2502 u104 104) u110 110),Z3686,Z5639⟩,⟨⟨(R (R Z1205 u8 8) u22 22),(R (R Z7205 u82 82) u88 88),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,(R u113 Z2744 113),(R (R Z4030 u8 8) u72 72),(R Z6050 u89 89)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6538,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u36 Z1828 36),(R (R Z7692 u44 44) u94 94),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3153 127),(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z694,(R Z6748 u82 82),Z694,Z694⟩,Z2236,Z3432,Z5127⟩,⟨⟨Z976,(R (R Z7027 u44 44) u110 110),Z976,Z976⟩,Z2541,Z3759,Z5751⟩,⟨⟨(R u92 (R u90 Z1433 90) 92),(R (R Z7253 u82 82) u110 110),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u127 Z2841 127),(R (R (R Z4738 u8 8) u72 72) u76 76),(R (R Z6144 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6226 u82 82) u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z7401 u88 88),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u79 Z344 79),(R Z6583 u44 44),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1977,(R (R Z7759 u44 44) u110 110),Z1977,Z1977⟩,(R u127 Z3249 127),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R Z6801 u44 44) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2345 u110 110),Z3547,(R Z5204 u22 22)⟩,⟨⟨Z1070,(R (R Z7120 u74 74) u94 94),Z1070,Z1070⟩,(R u113 Z2634 113),Z3854,Z5866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6322 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7524 u88 88) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u122 (R u90 Z3010 90) 122),(R (R (R Z4787 u8 8) u22 22) u72 72)⟩,⟨⟨(R u15 Z518 15),(R (R Z6640 u104 104) u110 110),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2084,(R (R Z7824 u44 44) u104 104),Z2084,Z2084⟩,(R u63 Z3267 63),(R Z4916 u76 76)⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z6853,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R u63 (R u15 Z2417 15) 63),Z3617,(R Z5316 u22 22)⟩,⟨⟨Z1154,(R (R Z7164 u44 44) u74 74),Z1154,Z1154⟩,(R Z2696 u100 100),(R (R (R Z3975 u8 8) u72 72) u76 76),Z5991⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z6416 u89 89),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1808,(R (R Z7553 u88 88) u110 110),Z1808,Z1808⟩,(R (R (R Z3097 u28 28) u44 44) u58 58),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u79 Z645 79),(R Z6703 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2145,(R u127 Z3300 127),(R Z5050 u76 76)⟩,⟨⟨Z949,(R (R Z6906 u82 82) u94 94),Z949,Z949⟩,(R u49 Z2511 49),Z3704,Z5694⟩,⟨⟨Z1341,(R (R Z7212 u82 82) u88 88),Z1341,Z1341⟩,(R Z2775 u22 22),(R (R Z4042 u8 8) u72 72),(R Z6084 u44 44)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z6544 u104 104),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u36 Z1837 36),(R Z7702 u94 94),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u127 Z3164 127),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R (R Z6757 u82 82) u104 104),(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,Z2241,Z3452,Z5140⟩,⟨⟨Z983,(R (R (R Z7046 u74 74) u82 82) u104 104),Z983,Z983⟩,(R u49 Z2547 49),Z3763,Z5826⟩,⟨⟨Z1447,(R (R (R Z7273 u44 44) u82 82) u104 104),Z1447,Z1447⟩,(R u127 Z2850 127),(R (R (R Z4744 u8 8) u72 72) u76 76),(R (R Z6162 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6250 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7469 u44 44) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2932 49),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u1 Z414 1),(R Z6594 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2016,(R Z7766 u118 118),Z2016,Z2016⟩,(R u127 Z3253 127),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨(R u79 Z752 79),(R Z6829 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2352,Z3575,Z5247⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z7124 u74 74) u94 94) u110 110),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u36 Z2655 36),Z3863,Z5895⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6334 u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7528 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3025 63),(R (R (R Z4793 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 Z551 79),(R (R Z6647 u104 104) u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2109,(R (R Z7830 u104 104) u118 118),Z2109,Z2109⟩,(R u63 Z3271 63),(R Z4997 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6866 u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u127 (R u79 Z2443 79) 127),Z3635,(R Z5360 u22 22)⟩,⟨⟨(R Z1177 u88 88),(R Z7178 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2700,(R (R (R Z3988 u8 8) u22 22) u72 72),(R Z6011 u44 44)⟩⟩,⟨⟨⟨Z194,(R Z6439 u89 89),Z194,Z194⟩,⟨(R Z1814 u100 100),(R (R (R Z7559 u44 44) u88 88) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u122 (R u92 Z3113 92) 122),(R (R Z4832 u8 8) u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R Z6731 u74 74) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u122 Z2170 122),Z3324,Z5069⟩,⟨⟨Z965,(R (R Z6954 u44 44) u88 88),Z965,Z965⟩,(R u113 Z2526 113),Z3722,Z5725⟩,⟨⟨(R Z1366 u28 28),(R (R Z7240 u82 82) u94 94),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2779 u22 22) u38 38),Z4697,(R Z6110 u74 74)⟩⟩,⟨⟨⟨Z281,(R Z6554 u110 110),Z281,Z281⟩,⟨(R Z1896 u38 38),(R (R Z7715 u94 94) u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3192,(R (R Z4877 u8 8) u72 72)⟩,⟨⟨(R u15 Z730 15),(R Z6765 u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2280,Z3465,Z5173⟩,⟨⟨(R u92 Z1005 92),(R (R Z7057 u74 74) u94 94),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R u113 Z2570 113),Z3810,Z5846⟩,⟨⟨Z1465,(R (R Z7279 u82 82) u110 110),Z1465,Z1465⟩,Z2871,(R (R (R Z4748 u8 8) u72 72) u76 76),(R (R Z6182 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6206 u82 82) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1497 u94 94),(R (R Z7313 u88 88) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2883,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u102 Z293 102),(R Z6563 u118 118),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1923,(R Z7734 u104 104),Z1923,Z1923⟩,(R u63 Z3235 63),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨(R u15 Z741 15),(R Z6788 u44 44),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2295,Z3495,Z5183⟩,⟨⟨Z1037,(R (R (R Z7088 u74 74) u88 88) u104 104),Z1037,Z1037⟩,(R u49 Z2610 49),Z3823,Z5856⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7512 u88 88) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u122 (R u90 Z2998 90) 122),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R Z6612 u44 44),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z2028 u104 104),(R Z7788 u44 44),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3259 127),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R u15 Z762 15),Z6839,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2361,Z3598,Z5294⟩,⟨⟨Z1129,(R (R Z7135 u74 74) u118 118),Z1129,Z1129⟩,(R u36 Z2667 36),Z3879,(R Z5939 u110 110)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6368 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u102 Z1755 102),(R (R Z7537 u88 88) u118 118),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u127 Z3062 127),(R (R (R Z4798 u8 8) u22 22) u72 72)⟩,⟨⟨Z567,(R Z6678 u44 44),Z567,Z567⟩,Z2130,(R u127 Z3293 127),(R Z5009 u76 76)⟩,⟨⟨(R Z887 u22 22),(R (R Z6876 u44 44) u118 118),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2478,Z3665,(R Z5415 u22 22)⟩,⟨⟨Z1189,(R (R Z7200 u82 82) u118 118),Z1189,Z1189⟩,(R u113 Z2738 113),(R (R Z4006 u8 8) u72 72),(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6526 u94 94) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u36 Z1822 36),(R (R Z7595 u89 89) u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3140 63),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z689,(R (R Z6743 u44 44) u74 74),Z689,Z689⟩,Z2217,Z3417,Z5095⟩,⟨⟨Z971,(R (R Z7017 u44 44) u104 104),Z971,Z971⟩,(R u113 Z2533 113),Z3749,Z5747⟩,⟨⟨(R u92 (R u90 Z1424 90) 92),(R (R Z7250 u82 82) u104 104),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R u127 Z2834 127),(R (R (R Z4734 u8 8) u72 72) u76 76),(R Z6131 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6216 u44 44) u82 82),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1516,(R (R Z7378 u44 44) u104 104),Z1516,Z1516⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u79 Z340 79),(R Z6575 u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7751 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u63 Z3242 63),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨(R u79 Z745 79),(R Z6797 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2342 u110 110),Z3521,Z5191⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z7093 u74 74) u88 88) u118 118),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2624 113),Z3830,Z5863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6294 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1631 u28 28),(R (R Z7519 u88 88) u94 94),(R Z1631 u28 28),(R Z1631 u28 28)⟩,(R u122 (R u90 Z3006 90) 122),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R Z480 u26 26),(R (R Z6635 u44 44) u104 104),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2038,(R (R Z7808 u44 44) u110 110),Z2038,Z2038⟩,(R u127 Z3263 127),(R Z4906 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z6846 u118 118),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2372 u38 38),Z3614,Z5308⟩,⟨⟨Z1150,(R (R Z7155 u74 74) u104 104),Z1150,Z1150⟩,Z2688,Z3885,Z5966⟩⟩,⟨⟨⟨Z139,(R (R Z6384 u44 44) u88 88),Z139,Z139⟩,⟨(R u36 Z1771 36),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u15 Z622 15),(R Z6691 u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2136,(R u127 Z3297 127),(R Z5035 u76 76)⟩,⟨⟨Z922,(R (R Z6890 u74 74) u94 94),Z922,Z922⟩,(R (R Z2504 u104 104) u110 110),Z3697,Z5645⟩,⟨⟨(R Z1256 u26 26),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2745 113),(R (R Z4034 u8 8) u72 72),Z6062⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6539,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u36 Z1830 36),(R Z7694 u94 94),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z3154 127),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z695,(R (R Z6750 u82 82) u88 88),Z695,Z695⟩,Z2237,Z3434,Z5134⟩,⟨⟨Z977,(R (R (R Z7039 u74 74) u82 82) u88 88),Z977,Z977⟩,(R u49 Z2542 49),Z3760,Z5752⟩,⟨⟨(R u92 (R u90 Z1435 90) 92),(R Z7254 u82 82),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,(R u127 Z2846 127),(R (R (R Z4739 u8 8) u72 72) u76 76),(R (R Z6150 u44 44) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6238 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1553,(R (R Z7407 u88 88) u110 110),Z1553,Z1553⟩,Z2912,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u79 Z346 79),(R Z6584 u44 44),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2001,(R Z7760 u44 44),Z2001,Z2001⟩,(R u127 Z3250 127),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R u79 Z749 79),(R (R Z6802 u88 88) u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2347,Z3553,(R Z5205 u22 22)⟩,⟨⟨Z1072,(R (R (R Z7121 u74 74) u94 94) u104 104),Z1072,Z1072⟩,(R u113 Z2635 113),Z3858,Z5867⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z6330 u44 44),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7525 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u122 (R u90 Z3011 90) 122),(R (R (R Z4788 u8 8) u22 22) u72 72)⟩,⟨⟨(R u15 Z519 15),(R Z6642 u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2105,(R (R (R Z7825 u44 44) u104 104) u118 118),Z2105,Z2105⟩,(R u63 Z3268 63),(R Z4917 u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6858 u44 44),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u63 (R u15 Z2420 15) 63),Z3618,(R Z5341 u22 22)⟩,⟨⟨Z1167,(R (R Z7170 u74 74) u118 118),Z1167,Z1167⟩,(R Z2697 u100 100),(R (R Z3978 u8 8) u72 72),Z5996⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z6430 u44 44) u89 89),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1809,(R (R Z7555 u88 88) u118 118),Z1809,Z1809⟩,(R u122 (R u92 Z3110 92) 122),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z6713 u74 74),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2154,Z3320,(R Z5057 u22 22)⟩,⟨⟨Z950,(R (R Z6948 u88 88) u94 94),Z950,Z950⟩,(R u49 Z2518 49),Z3706,Z5699⟩,⟨⟨Z1355,(R (R (R Z7213 u82 82) u88 88) u118 118),Z1355,Z1355⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4044 u8 8) u72 72),(R Z6086 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z6547,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1871,(R Z7709 u94 94),Z1871,Z1871⟩,(R u127 Z3166 127),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R (R Z6759 u44 44) u82 82),(R (R (R Z722 u74 74) u94 94) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,Z2269,Z3456,Z5144⟩,⟨⟨Z986,(R (R Z7047 u74 74) u82 82),Z986,Z986⟩,(R u49 Z2548 49),Z3764,Z5837⟩,⟨⟨Z1452,(R (R (R Z7274 u82 82) u104 104) u110 110),Z1452,Z1452⟩,(R u127 Z2852 127),(R (R (R Z4745 u8 8) u72 72) u76 76),(R Z6170 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6254,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7491 u88 88) u89 89),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u122 (R u113 Z2940 113) 122),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u1 Z415 1),(R Z6596 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2022,(R Z7771 u44 44),Z2022,Z2022⟩,(R u127 Z3254 127),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨(R u79 Z754 79),(R (R Z6832 u94 94) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2354,Z3578,Z5257⟩,⟨⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R Z7125 u74 74) u94 94),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,(R u36 Z2661 36),Z3864,(R Z5903 u89 89)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6338,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7529 u88 88) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3037 63),(R (R (R Z4794 u8 8) u22 22) u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z6655 u44 44),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2110,(R (R Z7833 u44 44) u110 110),Z2110,Z2110⟩,(R u63 Z3272 63),(R Z5001 u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6867 u104 104) u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u127 (R u79 Z2446 79) 127),Z3637,(R Z5361 u22 22)⟩,⟨⟨(R Z1179 u88 88),(R (R Z7181 u82 82) u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2705 49),(R (R Z3990 u8 8) u72 72),(R Z6012 u44 44)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6494 u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1815 u100 100),(R (R Z7561 u88 88) u110 110),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u92 Z3117 92),(R (R Z4833 u8 8) u72 72)⟩,⟨⟨(R u79 Z660 79),(R (R Z6734 u74 74) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u122 Z2176 122),Z3326,(R Z5083 u22 22)⟩,⟨⟨Z966,(R (R Z6955 u88 88) u110 110),Z966,Z966⟩,(R u113 Z2527 113),Z3735,Z5729⟩,⟨⟨(R u92 Z1375 92),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2806,Z4699,(R (R Z6114 u74 74) u88 88)⟩⟩,⟨⟨⟨(R u102 Z283 102),(R Z6555 u110 110),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1897,(R (R (R Z7716 u94 94) u104 104) u118 118),Z1897,Z1897⟩,Z3197,(R (R Z4878 u8 8) u72 72)⟩,⟨⟨(R u15 Z731 15),(R Z6772 u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2290 u76 76) u100 100),Z3488,Z5174⟩,⟨⟨Z1006,(R (R Z7071 u74 74) u94 94),Z1006,Z1006⟩,(R u122 (R u113 Z2575 113) 122),Z3813,Z5849⟩,⟨⟨Z1470,(R (R (R Z7283 u44 44) u82 82) u110 110),Z1470,Z1470⟩,Z2872,(R (R (R Z4749 u8 8) u72 72) u76 76),(R (R Z6190 u82 82) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16004 ok16004)
