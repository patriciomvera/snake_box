import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s30229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 9002893904764476096550) (lf 57349)) (node (lf 1035923583082487942) (lf 1117024657037197328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249052440094493409292) (lf 954876376337989708) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15772246187) (lf 1099000917242314812) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 136352529055760) (lf 9002956965054864048184) (lf 92368171745412)) (node (lf 4362461229) (lf 8855211866882985787432) (lf 4362461229) (lf 4362461229)) (node (lf 102158438020455122562727954) (lf 666607518017028104) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1099000919389798492) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 927836086473392172) (lf 3825655849) (lf 3825655849)) (node (lf 2040021) (lf 1099000914021089292) (lf 2040021) (lf 2040021)) (node (lf 2105591) (lf 8560181037701221892104) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 927836086473162768) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 9150666024534118629430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 1044940128319766570) (lf 15101304993) (lf 15101304993)) (node (lf 3408175) (lf 9002947933666353479692) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3490145) (lf 8560181056392919564330) (lf 1204363)) (node (lf 128105521160359) (lf 8264916049926136627228) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 1117012562409111628) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1098986069003329604) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740957921293) (lf 878301994170105896) (lf 8560226102284798001212) (lf 24740957921293)) (node (lf 7583834153) (lf 927833887450136616) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158341) (lf 1004411577682149384) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130793) (lf 6936642379230459625480) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 131954482479176) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 8043708252224643252268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 1004411578487455764) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 7231790286609372577804) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 1116988373152940048) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 117653516124224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 936853737799548978) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 7674647256766074994708) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3375481) (lf 8560181060790966075442) (lf 1155205)) (node (lf 129205167038635) (lf 981870486714056732) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 8265123246295321624660) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 936859779543466058) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 774704907278172292) (lf 954870334929666092) (lf 8560226106682844512324) (lf 774704907278172292)) (node (lf 133053390676114) (lf 6862972516317008347180) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470319253) (lf 747674510333100044) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435))) (node (node (lf 1319061) (lf 1080980471888609364) (lf 1319061) (lf 1319061)) (node (lf 33539064438813) (lf 95662612414510) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555702301) (lf 860280998456541222) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293443) (lf 6936804511016068513804) (lf 3293443) (lf 3293443))) (node (node (lf 1564815) (lf 119852807749648) (lf 1564815) (lf 1564815)) (node (lf 44535120437257) (lf 1008922871206674496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 909828286174543928) (lf 16577781959) (lf 16577781959)) (node (lf 3375433) (lf 8560136008302017871892) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208351879) (lf 107213658325008) (lf 8117450199120411656248) (lf 11208351879)) (node (lf 1548461) (lf 7896134290838605381660) (lf 1548461) (lf 1548461)) (node (lf 101553901350691461298454544) (lf 105013293342740) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224480056519836713138) (lf 1044949475577888848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 1080971124630487086) (lf 7748569370736682729546) (lf 1140957193)) (node (lf 31339772796967) (lf 8855256905078282829868) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 891789698409218060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007261) (lf 8560117987306438590472) (lf 2007261) (lf 2007261))) (node (node (lf 14698111123) (lf 1080949679992307728) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 100060658925622) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 1004423674323501094) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 7748515293456293724172) (lf 3375389) (lf 3375389))) (node (node (lf 11544100996) (lf 123151745384464) (lf 11544100996) (lf 11544100996)) (node (lf 1053962173398212802) (lf 963883575726948424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465768) (lf 1004410481660166204) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 8560226080294565445652) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 9002956955159259398182) (lf 548869)) (node (lf 3825541159) (lf 8264898035527627112476) (lf 3825541159) (lf 3825541159)) (node (lf 43435743043599) (lf 1080977167783411788) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974445) (lf 909834883244310596) (lf 1974445) (lf 1974445))) (node (node (lf 5033517067) (lf 878304192388087836) (lf 7453367414664683094076) (lf 5033517067)) (node (lf 3154452497) (lf 783718698971414568) (lf 3154452497) (lf 3154452497)) (node (lf 120410953375891) (lf 1004396184519131144) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 5460866824533992112136) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 113262784528448) (lf 14161436819) (lf 14161436819)) (node (lf 4362543145) (lf 1008900880974020652) (lf 4362543145) (lf 4362543145)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7748569334452799012872) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 1080958476085461008) (lf 121508719730829) (lf 121508719730829)) (node (lf 14228693186) (lf 102259682246714) (lf 14228693186) (lf 14228693186)) (node (lf 9445746397716005126304) (lf 860288695843356722) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424565) (lf 9003001976861882023948) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3309923) (lf 6936804531906789441586) (lf 1089541)) (node (lf 15637749897) (lf 783712101364776988) (lf 15637749897) (lf 15637749897)) (node (lf 8191291231262545068174) (lf 8043735292514105196622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 936857580520210502) (lf 16040714415) (lf 16040714415))) (node (node (lf 80999653353768227677749252) (lf 954855485616750627) (lf 7453376426261984362564) (lf 80999653353768227677749252)) (node (lf 11216124835161132335144) (lf 927833887450169384) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 51132995510293) (lf 1004417075240370184) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018101) (lf 7748299118475156291592) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237127) (lf 117660831105100) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 9150539918246993887276) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 936830092729516052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 8559955859918876213260) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 954863182198259728) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 113254932774976) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 1044957721042681906) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 7305739396888977145876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3506553) (lf 9002947954557074407474) (lf 1613957)) (node (lf 1053944578930204810) (lf 963856087936204828) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 990902981514461258) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 1080971124496269356) (lf 9002956971651933814852) (lf 5301723147)) (node (lf 7852204083) (lf 7600842279266732589100) (lf 7852204083) (lf 7852204083)) (node (lf 16443416773) (lf 860285394758287372) (lf 16443416773) (lf 16443416773)) (node (lf 16846315739) (lf 7305676339897124077576) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515681) (lf 1008926176385433690) (lf 1515681) (lf 1515681)) (node (lf 4094009373) (lf 981880382318706734) (lf 4094009373) (lf 4094009373)) (node (lf 12839366271999406669852) (lf 1004403883113906214) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3211529) (lf 7674674273965792755724) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 5100863504) (lf 4362346525) (lf 4362346525)) (node (lf 12101532530700077023240) (lf 1080981565829988416) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 1004417078461595704) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 7674728321559367811092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 107214597963792) (lf 7748524324844804292664) (lf 13356032135)) (node (lf 3154468903) (lf 8265096193911231774748) (lf 3154468903) (lf 3154468903)) (node (lf 16107839694) (lf 105015709261880) (lf 16107839694) (lf 16107839694)) (node (lf 16712114419) (lf 1098992666073096272) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907356971112272592904) (lf 107214598144054) (lf 8117513259410799607882) (lf 82209907356971112272592904)) (node (lf 93696104730988573316399126) (lf 837764093791649836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 936825694683004940) (lf 14430134423) (lf 14430134423)) (node (lf 1153058959936684220) (lf 7674692286165279014920) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1286173) (lf 819747494782369808) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1080963973643829302) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 1099000915765919782) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 7453376395475658784780) (lf 3359007) (lf 3359007))) (node (node (lf 1409156) (lf 963883575726948368) (lf 1409156) (lf 1409156)) (node (lf 8634058124478159274122) (lf 981901273039798344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925227) (lf 909830485197799484) (lf 1925227) (lf 1925227)) (node (lf 3211601) (lf 9002956945263654748180) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 6936804527508742930474) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 6862963500321660567580) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 1080980466318344268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 927848736091652124) (lf 9002893916859104002108) (lf 13624254603)) (node (lf 7583686673) (lf 819747495453573160) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 1004403881100640264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926621122665) (lf 6936606350433440595976) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046450943836164) (lf 123158389325888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 954857684640301100) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 1004403881905946644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 8560235080896750436360) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 95661806960656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1008908577555447866) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1004406082942500914) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 7748380189865518874644) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 9002839868166017318962) (lf 1409392645)) (node (lf 32438747504683) (lf 837755296893321244) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 8265105228598277226574) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 990900776048754758) (lf 7584161873) (lf 7584161873))) (node (node (lf 81000834017453136196747268) (lf 1008913530189774888) (lf 8560181070686570725444) (lf 81000834017453136196747268)) (node (lf 3959873587) (lf 1080956277062467624) (lf 3959873587) (lf 3959873587)) (node (lf 14832804051) (lf 1004423672310235144) (lf 14832804051) (lf 14832804051)) (node (lf 17249018089) (lf 6272640657369000624136) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 954876383787122766) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 9150666019036560490540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 990873288258060308) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 7674593209172499939340) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 102259413696528) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 123151745384512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004406083345154104) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 8117396136133673811988) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 7305757431078695960632) (lf 2617319431)) (node (lf 3020251149) (lf 1116978477548503068) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418129) (lf 8855446079352376918102) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846332147) (lf 1044946171204460618) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 107214061174830) (lf 7674755370644922777670) (lf 11745222791)) (node (lf 4094107669) (lf 8855220876281263800364) (lf 4094107669) (lf 4094107669)) (node (lf 121510330671253) (lf 828739303625916428) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 8560090965708674318344) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1117024662070427760) (lf 3959660571) (lf 3959660571)) (node (lf 12684992669) (lf 1080959575597318190) (lf 12684992669) (lf 12684992669)) (node (lf 121510733455517) (lf 882796792805621798) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 7231970430594467725324) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 119852807815184) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 1117015860944044096) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 1044940129259290680) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 9002893894868871446548) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 13086818320) (lf 7674755362948341383224) (lf 9740061023700435124228)) (node (lf 131403384971431) (lf 8265123215508996046876) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 122609103093823) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1044957723190165586) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 981891933365026870) (lf 9002956978249003581520) (lf 5570224147)) (node (lf 135801968418983) (lf 927836086473326636) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255893) (lf 1004418175020449804) (lf 15101255893) (lf 15101255893)) (node (lf 1056863) (lf 7674728314962298044424) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 954855485616750608) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 1008906378532192310) (lf 680003) (lf 680003)) (node (lf 53332555735073) (lf 860290894329774122) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 7674755338759085572108) (lf 3162407) (lf 3162407))) (node (node (lf 100617059377319) (lf 981901273039798288) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 1008923970718318664) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958123) (lf 1004417078730031164) (lf 1958123) (lf 1958123)) (node (lf 3195219) (lf 7674647266661679644710) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 8560136020396645777450) (lf 1597573)) (node (lf 57728185999369) (lf 7600833263271384809500) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 1080981565829988428) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194347) (lf 1044942878508122180) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 7748542341442337062972) (lf 13624369291)) (node (lf 4362444817) (lf 954855485616947240) (lf 4362444817) (lf 4362444817)) (node (lf 1744981) (lf 882810539452432392) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 8117197971152999383048) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14295474325) (lf 113262784528456) (lf 14295474325) (lf 14295474325)) (node (lf 136351858475176) (lf 1080958476085723180) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733439131) (lf 882810540257738772) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 954858784151683088) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 8265105217603160948794) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 891817741525762098) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 6936741465019331723284) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7674728338052042227762) (lf 10000343173)) (node (lf 102816082665643) (lf 8855274910680699322396) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523155985) (lf 9150593980134220103758) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 1044957722384859206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 774704907278172292) (lf 107213926957100) (lf 8117477227315245695044) (lf 774704907278172292)) (node (lf 133603213598867) (lf 8855401018067335692328) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 860268902083624972) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812360888) (lf 7453232278088559411208) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237141) (lf 1080977173353726030) (lf 1237141) (lf 1237141)) (node (lf 35738222026797) (lf 8855256906177794457646) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398294557) (lf 1044957719029415956) (lf 51133398294557) (lf 51133398294557)) (node (lf 3187075) (lf 7305676342096147333132) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 5100797968) (lf 1826971) (lf 1826971)) (node (lf 57729796874311) (lf 1008919572671742016) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 891817741928415288) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 7305757411287486660628) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 1417387) (lf 981870486714155036) (lf 1417387) (lf 1417387)) (node (lf 62128917192721) (lf 9150593986731289870426) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 945870277333106768) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 954870335063883822) (lf 9002947965552190685254) (lf 9346855575561)) (node (lf 1387141674337452052) (lf 819749695282135084) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1761367) (lf 1004406080392364044) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 7305739390291907379208) (lf 2105589) (lf 2105589))) (node (node (lf 10537361547) (lf 85766202163216) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8855401021365870575662) (lf 516151) (lf 516151)) (node (lf 14832803997) (lf 1004417077253636134) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9002857861673805905932) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 113254932774928) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 119852807848008) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404841) (lf 1098979471933562936) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457357) (lf 7748542319452104507412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152083120300038) (lf 117660831105040) (lf 8117504242315940200504) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 774711499179786280) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618214931) (lf 127556167467103) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 1044956066809110620) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 107214866546746) (lf 9003002015344788996178) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1008900880973955116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 1044912086343999500) (lf 1843415) (lf 1843415)) (node (lf 974959) (lf 9002893888271801679880) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 819749693805658128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 9150539923744552026166) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 1004410480452206634) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162411) (lf 9002920912068589207564) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 1008923970718318608) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388872717) (lf 1080983764853276744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1044940129527726140) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 7453367402570055188518) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 7674755353052736733222) (lf 90117)) (node (lf 1035927981128999046) (lf 6346436651858344083484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1695823) (lf 963883575726948428) (lf 1695823) (lf 1695823)) (node (lf 1974507) (lf 891820491177246788) (lf 1974507) (lf 1974507))) (node (node (lf 1138699) (lf 878296495806578716) (lf 8560280143281303289912) (lf 1138699)) (node (lf 3154485265) (lf 9150359772062875484200) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020456222074355730) (lf 1004384089891045384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1099005865245966440) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 1080971125435793466) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 954857684640268332) (lf 8120639543) (lf 8120639543)) (node (lf 2040033) (lf 860278798225293332) (lf 2040033) (lf 2040033)) (node (lf 2105583) (lf 9002902895471056437256) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 954857684640038928) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 102259413745722) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 1044928579018416170) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178801) (lf 8117513225325939146764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3514795) (lf 7674755355251759988778) (lf 1597579)) (node (lf 128104447402121) (lf 8855211860285916020764) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 1080987063388209228) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 1099000917779185732) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 878304193193394216) (lf 9002947960054632546364) (lf 42333143965709)) (node (lf 7583637521) (lf 1008898681950765096) (lf 7583637521) (lf 7583637521)) (node (lf 46734814781461) (lf 909801897895477256) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175943) (lf 113262784528460) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550600218) (lf 8265069181109560524844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 909808494965243924) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 7674512144379207122956) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 100059853537296) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 123151745351744) (lf 127008023109831) (lf 127008023109831)) (node (lf 133056612319426) (lf 1004418177570586674) (lf 133056612319426) (lf 133056612319426)) (node (lf 3440961) (lf 9002812830075578630164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 9002902918560800620594) (lf 13221601413)) (node (lf 102816082649227) (lf 1080949679992602652) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 8855419056655101018196) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731804368) (lf 1004417079669555274) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 94568470126724) (lf 963877534184423468) (lf 9002947964452679057476) (lf 94568470126724)) (node (lf 1089973376620322962) (lf 783720897457799212) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832804037) (lf 1004393985764278284) (lf 14832804037) (lf 14832804037)) (node (lf 2056427) (lf 9002758780282980319240) (lf 2056427) (lf 2056427))) (node (node (lf 1220745) (lf 981902379597906006) (lf 1220745) (lf 1220745)) (node (lf 4362575917) (lf 927837185984954414) (lf 4362575917) (lf 4362575917)) (node (lf 51132995575837) (lf 1004396186532397094) (lf 51132995575837) (lf 51132995575837)) (node (lf 3318163) (lf 7231952416195958210572) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 123151745286160) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 1080980466318344256) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1004413779926663224) (lf 16577781927) (lf 16577781927)) (node (lf 3424585) (lf 9002857866071852417044) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 107213926793232) (lf 8560172056890246201400) (lf 13355835527)) (node (lf 1417357) (lf 8043708243428550230044) (lf 1417357) (lf 1417357)) (node (lf 132506252353743) (lf 122606687084582) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 1044949469739343952) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 1116999921649516590) (lf 8117504252211544850506) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 9150404810258172526636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248573974) (lf 1004411577950584844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007229) (lf 9002839845076273135624) (lf 2007229) (lf 2007229))) (node (node (lf 12550627467) (lf 1116978477548142608) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 954863182198341686) (lf 4362575929) (lf 4362575929)) (node (lf 778327) (lf 1044957720237375526) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 8117450174931155845132) (lf 3391773) (lf 3391773))) (node (node (lf 1409192) (lf 131948912148496) (lf 1409192) (lf 1409192)) (node (lf 981897982089117834) (lf 1008919572671742024) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957033582760) (lf 891817742196850748) (lf 131957033582760) (lf 131957033582760)) (node (lf 3490127) (lf 9002947938064399990804) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3490139) (lf 8560280133385698639910) (lf 90119)) (node (lf 2751782921) (lf 8855193845887406506012) (lf 2751782921) (lf 2751782921)) (node (lf 100948774286038799349235726) (lf 963886874261880908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16108044460) (lf 1004413780731969604) (lf 16108044460) (lf 16108044460))) (node (node (lf 9597722763) (lf 107212853215260) (lf 7674728343549600366652) (lf 9597722763)) (node (lf 7583686697) (lf 783718699239850024) (lf 7583686697) (lf 7583686697)) (node (lf 133605092909203) (lf 860285394489851912) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 6124949611188743929864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 116561319460928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1080958476085690412) (lf 8120705081) (lf 8120705081)) (node (lf 67626206978131) (lf 860285395295158292) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 8560226073697495678984) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1116987273641295888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13222035588) (lf 927843783054786618) (lf 13222035588) (lf 13222035588)) (node (lf 843877) (lf 1004403883919212594) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3342691) (lf 7231952437086679138354) (lf 872488965)) (node (lf 128105521160329) (lf 783712102170083356) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 8265096221399022469198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 1004417079401119814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000833945388945089052676) (lf 954870334661230632) (lf 7674737355146901635140) (lf 81000833945388945089052676)) (node (lf 11216124825265393434640) (lf 954855485617045544) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327672045589) (lf 945830694914506760) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114409) (lf 8117233999950018412552) (lf 16712114409) (lf 16712114409))) (node (node (lf 1499287) (lf 119859854393420) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 8265105209906579554348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 1004417076045676564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 9002677717688710758412) (lf 2105593) (lf 2105593))) (node (node (lf 1319063) (lf 1080963973643681808) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 116553870311488) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 1098976173398679602) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7453313349478921994260) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3539321) (lf 9003001997752602951730) (lf 1105927)) (node (lf 1053944579064422538) (lf 981870486714122268) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 44535388905489) (lf 8265123247394833252438) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255332435) (lf 990902975072010314) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301985295) (lf 1116999921515298860) (lf 8560280149878373056580) (lf 5301985295)) (node (lf 4094058517) (lf 7822203208151649861676) (lf 4094058517) (lf 4094058517)) (node (lf 14295802005) (lf 801717705861644300) (lf 14295802005) (lf 14295802005)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707))) (node (node (lf 1515657) (lf 1080983770423492698) (lf 1515657) (lf 1515657)) (node (lf 103916399599773) (lf 1008901980485582894) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101305051) (lf 860290894061338662) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8117396131735627300876) (lf 3227913) (lf 3227913))) (node (node (lf 6509830173) (lf 113254932742160) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 1117010363385823296) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 945860937456959544) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195211) (lf 7748515297854340235284) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432016) (lf 8117459206319666413624) (lf 7305658333200028598407)) (node (lf 7449468971) (lf 8855392004271011168284) (lf 7449468971) (lf 7449468971)) (node (lf 131956429430990) (lf 105015977697340) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662549) (lf 990907373118521426) (lf 16443662549) (lf 16443662549))) (node (node (lf 1204243) (lf 927848737836482614) (lf 9002956974950468698186) (lf 1204243)) (node (lf 101717107957927) (lf 8855274919476792344620) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1004417075508805644) (lf 16577650887) (lf 16577650887)) (node (lf 1056891) (lf 8117414143935113560072) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 92363272028176) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 1116992771199664182) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 860285396771553322) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7674737324360576057356) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 1008919572671741968) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1008922871206674504) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 1004413780195098684) (lf 7449960523) (lf 7449960523)) (node (lf 3244369) (lf 8560280123490093989908) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 7231970447087142141994) (lf 1106053)) (node (lf 3825541129) (lf 774704902110019612) (lf 3825541129) (lf 3825541129)) (node (lf 114912858300615) (lf 1117009263874179148) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960527) (lf 1004418178778546244) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 7674737350748855124028) (lf 11476787339)) (node (lf 4362444841) (lf 8855274917277769089064) (lf 4362444841) (lf 4362444841)) (node (lf 8929188018558074372242) (lf 860290892048072712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306077753) (lf 7231754255613330292744) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 131954482479168) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297257) (lf 963864884029259820) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 860290892853379092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 9002956938666584981512) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 95662343831568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 1080966172667117626) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 882810542271004722) (lf 876579) (lf 876579)) (node (lf 3522871) (lf 8560036929110215540756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 7674692309255023198258) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 837755297430192156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523156041) (lf 9150548944137946316878) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577380161132323209296) (lf 1004423676470984774) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81000834017453136398098436) (lf 878297596391964716) (lf 9002902928456405270596) (lf 81000834017453136398098436)) (node (lf 63225878437907) (lf 7822347321140702724136) (lf 63225878437907) (lf 63225878437907)) (node (lf 14295916741) (lf 1044940126038065160) (lf 14295916741) (lf 14295916741)) (node (lf 141303956185273) (lf 6789149491433807593480) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 963883583041880142) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 6863008546213539004462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 1004423673115541524) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018081) (lf 8560036924712169029644) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 102259682131984) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 131948912148544) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 882810542673657912) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 8560117993903508357140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 7674692312553558081592) (lf 4764803079)) (node (lf 4094009357) (lf 927827290380402716) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 1044957722653294666) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 107214061240366) (lf 7748542346939895201862) (lf 13892706439)) (node (lf 7852236857) (lf 9150368781461153497132) (lf 7852236857) (lf 7852236857)) (node (lf 134705007206549) (lf 1004403881369075724) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 9002812823478508863496) (lf 2056437) (lf 2056437))) (node (node (lf 6107144219) (lf 774704900767711248) (lf 6107144219) (lf 6107144219)) (node (lf 103916332482716) (lf 1008901980485681198) (lf 103916332482716) (lf 103916332482716)) (node (lf 14832853149) (lf 1004410480183771174) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 7305757406889440149516) (lf 3195149) (lf 3195149))) (node (node (lf 1319069) (lf 123151745351696) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 1117024657037197376) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807456308923179341512744) (lf 1044936275599810616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342667) (lf 7674737328758622568468) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 13086851088) (lf 8117477220718175928376) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 6420241649148895789096) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 111063492976714) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 1098993765584724050) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 1008913531129298998) (lf 8560280156475442823248) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 954857684640202796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868629) (lf 990868890211549196) (lf 16711868629) (lf 16711868629)) (node (lf 1007735) (lf 7748515291257270468616) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 1080956277062172688) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 1080963973643862070) (lf 1614019) (lf 1614019)) (node (lf 70925010313249) (lf 1004406082405629994) (lf 70925010313249) (lf 70925010313249)) (node (lf 3211559) (lf 7748542315054057996300) (lf 3211559) (lf 3211559))) (node (node (lf 96218610196615) (lf 1008922871206674448) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 1080981565829988424) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 1004418178241675324) (lf 2056427) (lf 2056427)) (node (lf 3227987) (lf 9002812839971183280166) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 7305793452179133595690) (lf 1138823)) (node (lf 12416524455) (lf 7822194192156302082076) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 1117010363385823308) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 1044942872669577284) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 1008913529384468508) (lf 9002920938456868274236) (lf 13624500363)) (node (lf 7583834157) (lf 1080956277062369320) (lf 7583834157) (lf 7583834157)) (node (lf 51132995625029) (lf 882780300131205128) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 8559919828922833928200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14295408773) (lf 117660831105096) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 1116987273641558060) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 882786897200971796) (lf 138003542139083) (lf 138003542139083)) (node (lf 1827007) (lf 6272559594774731063308) (lf 1827007) (lf 1827007))) (node (node (lf 778273) (lf 963865983540641808) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 5100863552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 1004411580500721714) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 9002776801278559600660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122437) (lf 3506545) (lf 8560172053591711318066) (lf 1122437)) (node (lf 96218878664843) (lf 85766739329052) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412361) (lf 8265105231896812109908) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248952553) (lf 1098987168514957382) (lf 17248952553) (lf 17248952553))) (node (node (lf 85771370446980) (lf 107213927022636) (lf 9002920942854914785348) (lf 85771370446980)) (node (lf 102266796662930) (lf 8855446054063609479208) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330785941) (lf 666609717040283660) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))) (node (node (lf 1237129) (lf 963886881576763476) (lf 1237129) (lf 1237129)) (node (lf 35738222026781) (lf 837765192497971246) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398229021) (lf 1098983322371915796) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195139) (lf 8560054939110678544396) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 113254932676624) (lf 1237135) (lf 1237135)) (node (lf 44535120453641) (lf 1080977167783411776) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 891813887665029176) (lf 15638257831) (lf 15638257831)) (node (lf 3227975) (lf 7453331363877431509012) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 7453367412465659838520) (lf 10134560903)) (node (lf 12684992683) (lf 1008892084881031196) (lf 12684992683) (lf 12684992683)) (node (lf 101553901350691461298487368) (lf 122604673818632) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16846315731) (lf 1004418179583852624) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973581) (lf 963877534318641198) (lf 8117513257211776352326) (lf 1140973581)) (node (lf 11363716799950966112276) (lf 7600878308063751618604) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 65426781003847) (lf 882810539720867852) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985309) (lf 7674674271766769500168) (lf 17248985309) (lf 17248985309))) (node (node (lf 12550643867) (lf 85766739034128) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 8855446057362144362542) (lf 516143) (lf 516143)) (node (lf 1008927827197329564) (lf 1004418176765280294) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3490065) (lf 7305793435686459179020) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 116553870311440) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 123151745384520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915945) (lf 1099000916973879352) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359055) (lf 8117477200926966628372) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205152083120300036) (lf 119859854393360) (lf 8560226100085774745656) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 774711499985092648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 860264503768612872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 1044957723861254236) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 107214866579514) (lf 9003056058540317540434) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1080958476085624876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040023) (lf 1044957718492545036) (lf 2040023) (lf 2040023)) (node (lf 909407) (lf 7674737322161552801800) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 94562295316496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 909820589593149482) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195179) (lf 7748569336651822268428) (lf 3195179) (lf 3195179))) (node (node (lf 127005875364007) (lf 1080981565829988368) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 1080987063388209224) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 1044938474623066172) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 7674728331454972461094) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 9002947947960004640806) (lf 155653)) (node (lf 1035927981531652230) (lf 756690504137375772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523139655) (lf 981897974504865868) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175161517) (lf 891820484734795844) (lf 16175161517) (lf 16175161517))) (node (node (lf 2885787659) (lf 878297595318222876) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 7583686701) (lf 6715398561528040243240) (lf 7583686701) (lf 7583686701)) (node (lf 120410953392339) (lf 1004393985495842824) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 1099005860212703327) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 13086818368) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 963864884029227052) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354475983060) (lf 1004393986301149204) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105567) (lf 7674755336560062316552) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 963864884028997648) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 102259682181178) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821457) (lf 1098971775352168490) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 9002956940865608237068) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3539297) (lf 7748569353144496685098) (lf 1597587)) (node (lf 12416524425) (lf 9150359765465805717532) (lf 12416524425) (lf 12416524425)) (node (lf 131405532684431) (lf 1117015860944044108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 909835982755938374) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 107213658587176) (lf 9002956967253887303740) (lf 42334217707533)) (node (lf 7583834129) (lf 1080956277062434856) (lf 7583834129) (lf 7583834129)) (node (lf 64327135158293) (lf 1004413776705437704) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 7305577260705321746440) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 116553870311459) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 8265096202707324796972) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 7748299120674179547148) (lf 8657969249) (lf 8657969249))) (node (node (lf 778255) (lf 100060390408208) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 131948912115776) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 1044940128856637490) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 6936804515414115024916) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3449251) (lf 9002920932959310135346) (lf 1220741)) (node (lf 1053944579064430763) (lf 85767007830044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62127843434513) (lf 9150566961834990714964) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 945866978798223434) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 981891932693938220) (lf 8117513256112264724548) (lf 1171471)) (node (lf 4094107699) (lf 783720897994670124) (lf 4094107699) (lf 4094107699)) (node (lf 16443482325) (lf 860280996711710732) (lf 16443482325) (lf 16443482325)) (node (lf 2056411) (lf 6936741458422261956616) (lf 2056411) (lf 2056411))) (node (node (lf 1515669) (lf 1008923977362178134) (lf 1515669) (lf 1515669)) (node (lf 4362575901) (lf 954858784151830574) (lf 4362575901) (lf 4362575901)) (node (lf 12839366271999406669900) (lf 860285396503117862) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3326211) (lf 7305739392490930634764) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 131948912050192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729796874249) (lf 1117009263874179136) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 936853738202202168) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 7305793440084505690132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 107214061027344) (lf 9002893914660080746552) (lf 11208417415)) (node (lf 12684992653) (lf 8855364982673246896156) (lf 12684992653) (lf 12684992653)) (node (lf 131956429430990) (lf 105014769737770) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121131093) (lf 1044957723055947856) (lf 8121131093) (lf 8121131093))) (node (node (lf 5435957261) (lf 107214598045750) (lf 8560226109981379395658) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 837764092986343468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 909804096918732812) (lf 14430134471) (lf 14430134471)) (node (lf 16443482301) (lf 7231970428395444469768) (lf 16443482301) (lf 16443482301))) (node (node (lf 14698111115) (lf 774711497837576208) (lf 14698111115) (lf 14698111115)) (node (lf 4362543137) (lf 1080963973643763766) (lf 4362543137) (lf 4362543137)) (node (lf 778319) (lf 1098983323579875366) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 8560172032700990390284) (lf 3490077) (lf 3490077))) (node (node (lf 11544100996) (lf 136347495530512) (lf 11544100996) (lf 11544100996)) (node (lf 1053955576127045770) (lf 1080977167783411784) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355080093864) (lf 891816086688284732) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539279) (lf 8117513229723985657876) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 9003056034351061729318) (lf 155655)) (node (lf 7046766631) (lf 6420241642551826022428) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 981901273039798348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 936856481008582724) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 107212853280796) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 4362461201) (lf 7822203205952626606120) (lf 4362461201) (lf 4362461201)) (node (lf 133605361344659) (lf 1004400582565707784) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 117660831105088) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1116987273641525292) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278171) (lf 1004400583371014164) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 819750793317302288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561454579844) (lf 954865381221662778) (lf 116561454579844) (lf 116561454579844)) (node (lf 876647) (lf 860290894866645042) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 6936723450620822208532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 7305739413381651562546) (lf 1409359877)) (node (lf 1044936279962468488) (lf 8855220867485170778140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 8855392031758801862734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 963877533915988008) (lf 7748524331441874059332) (lf 81000834017446539126980612)) (node (lf 11216124835160998084624) (lf 981877083783921704) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 64327135043605) (lf 1004418174752014344) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 8559955857719852957704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1761431) (lf 123158389325900) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 8265123224305089069100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 945837291984273428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 6272640659568023879692) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 1116992771199516688) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 117653516156992) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 1099000916571226162) (lf 7986815079) (lf 7986815079)) (node (lf 3195205) (lf 7674674278363839266836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 9003056040948131495986) (lf 1006706695)) (node (lf 1417261) (lf 1008892084880998428) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8855419057754612645974) (lf 62128917192781) (lf 62128917192781)) (node (lf 7718199347) (lf 1004423676739420234) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 9003002007648207601732) (lf 11745222795)) (node (lf 7852236851) (lf 7895990184446622285868) (lf 7852236851) (lf 7852236851)) (node (lf 16443416725) (lf 1004400582834143244) (lf 16443416725) (lf 16443416725)) (node (lf 16846250203) (lf 7231925392399170682888) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302433935496) (lf 1080987068958376032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107373) (lf 1080959575597252654) (lf 12685107373) (lf 12685107373)) (node (lf 123709890977949) (lf 1004406082137194534) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 8560117989505461846028) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 116553870278672) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 1080983764853276736) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500754985) (lf 990893079467360312) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244363) (lf 8117450179329202356244) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 4295254032) (lf 8560181064089500958776) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 8043744272225569259548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131956429430990) (lf 107764958093380) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712114389) (lf 1004423677276291154) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422724115) (lf 954870335600754742) (lf 9003002010946742485066) (lf 3422724115)) (node (lf 135802102669491) (lf 94562832351276) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 945860934504169484) (lf 14430036119) (lf 14430036119)) (node (lf 1056887) (lf 8560136001704948105224) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 92363808899088) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 954863182198439990) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 8117459182130410602508) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1080977167783411728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 1080980466318344264) (lf 51132727140427) (lf 51132727140427)) (node (lf 8255266891) (lf 936853738470637628) (lf 8255266891) (lf 8255266891)) (node (lf 3342673) (lf 9003001981259928535060) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 7305757423382114566186) (lf 1138821)) (node (lf 7046897705) (lf 774704902646890524) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967755) (lf 981902372551442508) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927759) (lf 990899676537126980) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 8560181066288524214332) (lf 13624270987)) (node (lf 3020234769) (lf 92363809095720) (lf 3020234769) (lf 3020234769)) (node (lf 8929206032956583854226) (lf 846751503112175624) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259515496) (lf 7305541231908302716936) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14295408787) (lf 136352529055808) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 981879282807177260) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439179) (lf 846758100181942292) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 8560280116893024223240) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 95662612267024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687948871) (lf 8265096210403906191418) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 882803389875388466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 9002758786880050085908) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 9002857882564526833714) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 837755297698627612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412365) (lf 8265123242996786741326) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194345) (lf 1044943978019749958) (lf 16175194345) (lf 16175194345))) (node (node (lf 95118293049483) (lf 878301994438541356) (lf 7674755369545411149892) (lf 95118293049483)) (node (lf 133603213631667) (lf 7896161319033439420456) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416787) (lf 1098953083654496264) (lf 16443416787) (lf 16443416787)) (node (lf 17249018041) (lf 6936723444023752441864) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642887) (lf 981897981551394894) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 819750793988456494) (lf 1548349) (lf 1548349)) (node (lf 53332555816989) (lf 1044940126843371540) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952545) (lf 6789167508031340363788) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 1080966172666970128) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 136347495530560) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 882806688410271800) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 9002839851673342902292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 8117414170323392626744) (lf 4764917767)) (node (lf 12684992683) (lf 954848888547278876) (lf 12684992683) (lf 12684992683)) (node (lf 53331750363153) (lf 9150666042126304673878) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 107214061273134) (lf 7748569368537659473990) (lf 13892968591)) (node (lf 7852204053) (lf 819749694476828716) (lf 7852204053) (lf 7852204053)) (node (lf 134704470204565) (lf 860290892316508172) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056413) (lf 6936804508817045258248) (lf 2056413) (lf 2056413))) (node (node (lf 6107389979) (lf 783712100156669968) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 1080959575597350958) (lf 532543) (lf 532543)) (node (lf 15101305045) (lf 1004411579695415334) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7674692288364302270476) (lf 3244301) (lf 3244301))) (node (node (lf 15100813469) (lf 131948912115728) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 113254932774984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 1044957721445335096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375437) (lf 8560181044298291658772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 113262784528400) (lf 9002920936257845018680) (lf 79791760605864921497911300)) (node (lf 855780147877691534) (lf 6715389554328785485864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 47834460741651) (lf 115461539487826) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1080971125167358006) (lf 9003056057440805912656) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 963864884029161516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761493) (lf 1004423672578670604) (lf 1761493) (lf 1761493)) (node (lf 1007727) (lf 8117450172732132589576) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 1116985074618007568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1116992771199696950) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 882810541734133802) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227943) (lf 8117477196528920117260) (lf 3227943) (lf 3227943))) (node (node (lf 127005338443943) (lf 1080980466318344208) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688525) (lf 1117010363385823304) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925323) (lf 990896933999181884) (lf 1925323) (lf 1925323)) (node (lf 3277139) (lf 8560118003799113007142) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 7674728333653995716650) (lf 1204359)) (node (lf 11342766217) (lf 7895981168451274506268) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967695) (lf 1008926169741606988) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1044957722250641476) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 7748569363040101335100) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 1116985074618204200) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045651) (lf 1004410478170505224) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710125199416) (lf 6124985639985762959368) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954848892909928580) (lf 119859854393416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064487979) (lf 7822347323339725979692) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 1004410478975811604) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445859000902036996286) (lf 6789068428839538032652) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 1008901980485435408) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 113254932742208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 909824987639660594) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 6789203541226405904404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 9002893911361545863218) (lf 13221568645)) (node (lf 129204361732267) (lf 85767007764508) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434569) (lf 8855401042256591503444) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175145169) (lf 1099000917913403462) (lf 16175145169) (lf 16175145169))) (node (node (lf 94567463469188) (lf 107213927055404) (lf 7748569367438147846212) (lf 94567463469188)) (node (lf 133053390700723) (lf 9150666016837537234984) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470319301) (lf 1004384090159480844) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255266907) (lf 7748380183268449107976) (lf 8255266907) (lf 8255266907))) (node (node (lf 1515671) (lf 981901280086278228) (lf 1515671) (lf 1515671)) (node (lf 4094124077) (lf 8855274920576303972398) (lf 4094124077) (lf 4094124077)) (node (lf 53332555767885) (lf 1098959680724262932) (lf 53332555767885) (lf 53332555767885)) (node (lf 3219847) (lf 6936777489418304241676) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 116553870213136) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 963886874261880896) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1004411580903374904) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 7674692292762348781588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 7674728341350577111096) (lf 11208302727)) (node (lf 11611234445) (lf 1080949679992700956) (lf 11611234445) (lf 11611234445)) (node (lf 101553310987325458780586000) (lf 105012756471820) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16846315699) (lf 990906273606893648) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 981891932828155950) (lf 8560280150977884684358) (lf 1140973577)) (node (lf 1387172460931514388) (lf 7896026213243641315372) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 47834326425623) (lf 882782499154460684) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 7748461248061741924360) (lf 2105565) (lf 2105565))) (node (node (lf 14698127515) (lf 85767007469584) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 9150666020136072118318) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 990896932522786854) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 7453367388276404027404) (lf 3178773) (lf 3178773))) (node (node (lf 417827) (lf 117653516156944) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 131948912148552) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 882810542942093372) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408207) (lf 9002920916466635718676) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11342520455) (lf 123158389325840) (lf 9002947957855609290808) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 7600833269868454576168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 630578720997998600) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 1098999268176199772) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 927848738104918074) (lf 9003056064037875679324) (lf 12013707411)) (node (lf 1515577) (lf 1116987273641459756) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 1098983321835044876) (lf 16711950549) (lf 16711950549)) (node (lf 115457138689183988937637950) (lf 7748524298456525225992) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 94562832187408) (lf 103914386186389) (lf 103914386186389)) (node (lf 46734412161093) (lf 8855401025763917086774) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450596896) (lf 1004413778987139114) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3309867) (lf 8117504218126684389388) (lf 3309867) (lf 3309867))) (node (node (lf 819750800968704134) (lf 1008926169741606928) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51132458639373) (lf 1117015860944044104) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 1044957721713770556) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 7748515307749944885286) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 8560235097389424853030) (lf 286725)) (node (lf 1384489) (lf 7600815248872875294748) (lf 1384489) (lf 1384489)) (node (lf 61028331806791) (lf 1008919572671742028) (lf 61028331806791) (lf 61028331806791)) (node (lf 1925293) (lf 1004411581708681284) (lf 1925293) (lf 1925293))) (node (node (lf 5033271307) (lf 878301993364799516) (lf 7305793462074738245692) (lf 5033271307)) (node (lf 4362461225) (lf 783718698434543656) (lf 4362461225) (lf 4362461225)) (node (lf 133605361377491) (lf 860280996443275272) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 1099005867393450088) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 13086851136) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 981879282807144492) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 8560199052099731406856) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 1008900880973791248) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115943859833552900) (lf 1080966172667019322) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101206689) (lf 1099000916034355242) (lf 15101206689) (lf 15101206689)) (node (lf 3326257) (lf 8560280119092047478796) (lf 3326257) (lf 3326257)))) (node (node (node (lf 873778601320824964) (lf 3162467) (lf 9002947950159027896362) (lf 873778601320824964)) (node (lf 15637881001) (lf 6862972507520915324956) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297862) (lf 1117024657037197388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 927848736896958504) (lf 8560280145480326545468) (lf 42334217805837)) (node (lf 11215908652483279650832) (lf 1116985074618269736) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327672045637) (lf 936823495659749384) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283625) (lf 7674512142180183867400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237139) (lf 116561319460940) (lf 1237139) (lf 1237139)) (node (lf 103916399583387) (lf 8855392013067104190508) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 936853735786283028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 8117234002149041668108) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 100060658843664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 136347495497792) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047258181) (lf 1044932977064927282) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 7231952420594004721684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 8560226096787239862322) (lf 13221666949)) (node (lf 1053937981860438154) (lf 927827290380369948) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750395977) (lf 8855446078252865290324) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679251) (lf 1004418179181199434) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 1008913530458210348) (lf 8560235113882099269700) (lf 5301739535)) (node (lf 3825623061) (lf 783720898263105580) (lf 3825623061) (lf 3825623061)) (node (lf 14832803989) (lf 765688908842614796) (lf 14832803989) (lf 14832803989)) (node (lf 2056379) (lf 7231889363602151653384) (lf 2056379) (lf 2056379))) (node (node (lf 1319049) (lf 1080981571400237142) (lf 1319049) (lf 1319049)) (node (lf 35738221912093) (lf 963865983540789294) (lf 35738221912093) (lf 35738221912093)) (node (lf 105180088500219139439820828) (lf 1004400584578973734) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3178761) (lf 7453313345080875483148) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 136347495432208) (lf 2214830097) (lf 2214830097)) (node (lf 12101424440460528091144) (lf 1008923970718318656) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 936849883938816056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539273) (lf 7453367392674450538516) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355901063) (lf 100059182293008) (lf 7674737348549831868472) (lf 13355901063)) (node (lf 1433647) (lf 8043735265026314502172) (lf 1433647) (lf 1433647)) (node (lf 15034097870) (lf 105015306608690) (lf 15034097870) (lf 15034097870)) (node (lf 13724918087124272316500) (lf 1098992671106433104) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5435957257) (lf 107214598111286) (lf 9002947967751213940810) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 837764093523214380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650899) (lf 1004413776973873164) (lf 16577650899) (lf 16577650899)) (node (lf 1810621) (lf 7305757404690416893960) (lf 1810621) (lf 1810621))) (node (node (lf 14698373275) (lf 783718697226534928) (lf 14698373275) (lf 14698373275)) (node (lf 8657575993) (lf 954863182198407222) (lf 8657575993) (lf 8657575993)) (node (lf 1843423) (lf 1098969576328912934) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 9002893890470824935436) (lf 3522845) (lf 3522845))) (node (node (lf 1376388) (lf 954876376337989648) (lf 1376388) (lf 1376388)) (node (lf 1053962173196812426) (lf 963886874261880904) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355549880488) (lf 1004411581171810364) (lf 136355549880488) (lf 136355549880488)) (node (lf 3178833) (lf 8560235087493820203028) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3178845) (lf 9002812842170206535722) (lf 155659)) (node (lf 31338833174537) (lf 6715389547731715719196) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 1008922871206674508) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 1004417079266902084) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 107212853313564) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 7583834159) (lf 8855220874082240544808) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 860288693024784392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440393833) (lf 6789032397843495747592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704491029) (lf 119859854393408) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023593) (lf 927836086473424940) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978123) (lf 860288693830090772) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 8117513223126915891208) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 837765192095219728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 1080966172667084858) (lf 116561454579844) (lf 116561454579844)) (node (lf 942183) (lf 846774592856358962) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 7231871355800711905300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 7674674294856513683506) (lf 4630585349)) (node (lf 1400875) (lf 819740899189112860) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 9150539936938691559502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 1004418178912763974) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000834017453136398098442) (lf 981891932425502760) (lf 8117459212916736180292) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 1008898681950797864) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 990866691188293640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114361) (lf 9002677715489687502856) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159251) (lf 131954482479180) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 8855446056262632734764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 7231871351402665394188) (lf 2105569) (lf 2105569))) (node (node (lf 1564833) (lf 102258876825616) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 119852807848000) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 860290895269298232) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 7748461254658811691028) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 7231970454783723536440) (lf 1543577607)) (node (lf 4094009387) (lf 1080949679992668188) (lf 4094009387) (lf 4094009387)) (node (lf 53331750395921) (lf 9150566962934502342742) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 1044946177043005514) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 878304193596047406) (lf 9003056050843736145988) (lf 13892706443)) (node (lf 7852154901) (lf 8264925065921484406828) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206597) (lf 860288693293219852) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250171) (lf 7305712368694143107080) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 1117015865977405536) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1116988373153087534) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 882810541465698342) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 9002839847275296391180) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 117653516124176) (lf 6509830161) (lf 6509830161)) (node (lf 58829174317131) (lf 1080987063388209216) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 1004423675531460664) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 8560172037099036901396) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926016521) (lf 13086752784) (lf 9002902921859335503928) (lf 40134926016521)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107962577) (lf 122608834625599) (lf 16107962577) (lf 16107962577)) (node (lf 136355885498580) (lf 1044950569250971730) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570207763) (lf 963877534855512118) (lf 8560235120479169036368) (lf 5570207763)) (node (lf 135802102669479) (lf 94563100786732) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 945832893937762316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 7305793433487435923464) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 92364077334544) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 981884780365316150) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 860288695306485802) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 8560181039900245147660) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 963886874261880848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 981902372551442504) (lf 44535388921869) (lf 44535388921869)) (node (lf 7181262891) (lf 936852082962071612) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 9003056024455457079316) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7674692304856976687146) (lf 1204357)) (node (lf 7046766601) (lf 774704902915325980) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300559) (lf 1008923970718318668) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 1004423676336767044) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 981870486713819164) (lf 7674755365147364638780) (lf 11476885643)) (node (lf 7583670313) (lf 92364077531176) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056095482002) (lf 1004406080123928584) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 7674476113383164837896) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 13086851144) (lf 10537312389) (lf 10537312389)) (node (lf 16711622825) (lf 1008900880974053420) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958111) (lf 9003001974662858768392) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 927837185984806928) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 8855392020763685584954) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 6789167512429386874900) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 7305793456577180106802) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 8043618171436002656284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434573) (lf 8855446074954330406990) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194321) (lf 1044943972181205062) (lf 16175194321) (lf 16175194321))) (node (node (lf 95118293049477) (lf 878304193461829676) (lf 7748542345840383574084) (lf 95118293049477)) (node (lf 133602945163411) (lf 8855392010868080934952) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 1099000913752653832) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 7231871349203642138632) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 7896026214343152943150) (lf 4362575931) (lf 4362575931)) (node (lf 51133398294605) (lf 1044916484390510612) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162371) (lf 7231889365801174908940) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 4832362512) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 954876376337989696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1004410481391730744) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 7231970434992514236436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 9002857885863061717048) (lf 4765048839)) (node (lf 11611234445) (lf 963856087936237596) (lf 11611234445) (lf 11611234445)) (node (lf 62127843385361) (lf 8855446081551400173658) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880275) (lf 1099000918181838922) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837190347636870) (lf 927848737299611694) (lf 8560226107782356140102) (lf 927837190347636870)) (node (lf 7852236821) (lf 819749695013699628) (lf 7852236821) (lf 7852236821)) (node (lf 9003002017000365523092) (lf 846753702135431180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 7231952413996934955016) (lf 2056381) (lf 2056381))) (node (node (lf 10537361555) (lf 837755296490422288) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 8855392014166615818286) (lf 516155) (lf 516155)) (node (lf 15101304989) (lf 1004413778718703654) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 8560136003903971360780) (lf 3326221) (lf 3326221))) (node (node (lf 1843361) (lf 136347495497744) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 116553870311496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 1098983324787834936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 9002902902068126203924) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152082650513412) (lf 116561319460880) (lf 7748569360841078079544) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 6862963506918730334248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026216531) (lf 120959097626716) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 1044956072647655516) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 107214866481210) (lf 8560280157574954451026) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 981879282807078956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950551) (lf 1044940126306500620) (lf 16711950551) (lf 16711950551)) (node (lf 1007711) (lf 8560172030501967134728) (lf 1007711) (lf 1007711))) (node (node (lf 85837127537679366701088780) (lf 783720896249823248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8855392018564662329398) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 882798991828877354) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 8560199054298754662412) (lf 3309863) (lf 3309863))) (node (node (lf 100616656707719) (lf 981902372551442448) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140421) (lf 1008926169741606984) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925291) (lf 990895278490615868) (lf 1925291) (lf 1925291)) (node (lf 3424597) (lf 8560136018197622521894) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 8560172049193664806954) (lf 1597575)) (node (lf 15637749927) (lf 8043555121041219354652) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 1080983764853276748) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1098986074036666436) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 878296496611885096) (lf 8117504244514963456060) (lf 1155085)) (node (lf 4362412049) (lf 92364077596712) (lf 4362412049) (lf 4362412049)) (node (lf 51132995624981) (lf 891817738707189768) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130805) (lf 6789068426640514777096) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 123158389325896) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 7896134299634698403884) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855819) (lf 891794096455729172) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 6936642381429482881036) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1080959575597105168) (lf 778267) (lf 778267)) (node (lf 98531217821732469624815622) (lf 116553870278720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1004413779524010034) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 6936777493816350752788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 7674737345251296985138) (lf 10000375941)) (node (lf 102815948431499) (lf 954848888547180572) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523123217) (lf 9150548947436481200212) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248952529) (lf 936859785985917002) (lf 17248952529) (lf 17248952529))) (node (node (lf 94568470126730) (lf 927848737165393964) (lf 8117504248913009967172) (lf 94568470126730)) (node (lf 133053122240658) (lf 6715398563727063498796) (lf 133053122240658) (lf 133053122240658)) (node (lf 117112149942421) (lf 860278797688422412) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255135803) (lf 8117315064743311228936) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805747849) (lf 1008922877850550356) (lf 10805747849) (lf 10805747849)) (node (lf 4094124061) (lf 95662343979054) (lf 4094124061) (lf 4094124061)) (node (lf 53332555767837) (lf 1099000914557960212) (lf 53332555767837) (lf 53332555767837)) (node (lf 3285391) (lf 9002812825677532119052) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 117653516058640) (lf 1826967) (lf 1826967)) (node (lf 57729796874309) (lf 981901273039798336) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 909832140437930040) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 8117414150532183326740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 107212852920336) (lf 7748515317645549535288) (lf 13355786375)) (node (lf 12684992653) (lf 1116978477548535836) (lf 12684992653) (lf 12684992653)) (node (lf 101553901350691461298487312) (lf 122605479125012) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16309182643) (lf 1004423677142073424) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 1008913530592428078) (lf 9003056051943247773766) (lf 18143082815497)) (node (lf 1499191) (lf 8043600165833586163756) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1004410478438940684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105533) (lf 8117396129536604045320) (lf 2105533) (lf 2105533))) (node (node (lf 12550627475) (lf 954848888546885648) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 100060390490166) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 990883183862710310) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 7674728317161321299980) (lf 3326229) (lf 3326229))) (node (node (lf 11611218053) (lf 119852807847952) (lf 11611218053) (lf 11611218053)) (node (lf 120410416439435) (lf 954876376337989704) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880550) (lf 882808887433527356) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440975) (lf 8117504222524730900500) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11342520453) (lf 131954482479120) (lf 8560235107285029503032) (lf 11342520453)) (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 102158438002440724053245970) (lf 1004379691844468744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 1098999263142862940) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 981891933633462330) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 94563100852268) (lf 4362543159) (lf 4362543159)) (node (lf 1843413) (lf 1098955282677751820) (lf 1843413) (lf 1843413)) (node (lf 2105595) (lf 8117459179931387346952) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 94563100622864) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943860034904130) (lf 8265123229802647207990) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305041) (lf 1004423674591936554) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 8560226075896518934540) (lf 3326251) (lf 3326251))) (node (node (lf 1035927981531660455) (lf 1080987063388209168) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12249052440094493458444) (lf 1117024657037197384) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250155) (lf 1098981670956818492) (lf 16846250155) (lf 16846250155)) (node (lf 3473751) (lf 8560172046994641551398) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p30229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ce1bb9172a2f7197c8bd516b86ee45aa8a7c36b229d45961ab9164a2db0ddc8b6515986da45628a3c361228d03ee1ae80faa257154c89541e1808a078289ac047226909de1b0827684fb0d8413e442f8ada10ba292c5690a490e261b9838887d30ddc1f443e386ee0f8a1f0c37707c110a62b68428884f15b4213442d8ada10b217ac35f05e90be61af82f885f70d7c17d448f86f2123a199c35d06650cb61ae832c86570d74195449786f2125a248c37909210ebe1ba83ae89df15ac27742f386be0bca17bc35f05ed0ec61ba83b0875b0dd41d643a986ea0ea21d5c37507550f961bb83e487cf0ddc1f3449586f21252296c5690a5914a62b485288a4f15a4293452b8ad214aa88fc377223d16262b38588a3fb0dd48fe4ffd862a3ff28e3c379238d45461af9150a41b010c1c544d5808e1352905c61f0c85482601a8384a40f1e44400c82310011e3e422878ea40b056c0c5520383fa400600981e69f1f3e3c80052018c06168a8ffc165228947f603485c5076147ee06880cd004d0e161b58384a3f3166c00f82009ffb0d7c33f812b05ed3e462af87290af10a5e14a82971389124e1bc84929f1f3e3c7c884ad1ff93e3e25284a11f1d47de01d81e482f3072419d815102f147d625290c4a3e712b425290c6a3e31c842b191ed08e62014403885510a220643fd8579032e13828f7c7210a7e3aac0e5882502f21d9e3d48766a3db055435f84730a2147ae363832c8afb157c2be438d807a0e328f4c56b0ace14128f3c5bb0bc9479630d86190b45478e1af812b05e547860e5853f0abe1c842bc869523bf2074421c84510853aae2af81cb0a7e15e274cd1df1d3205c40b98e889d333aac0b68e988bc316ec2f051df9d423a440b78eeaa1f33fb486684a321f1124e32f8492a013056405a818aa0033e5480484a32001477669f8e750946388a852cfc3214a128c84844938212124a8edc72d22c247142d151d986ee18042d151d78082098c0f2432f86ba0cba8eac1a9036605323bfc79f0efd474e75a8e9d02da3a2a8e8c1b1037e05328e7d1c1239b074c0d9818ea39703fc24a51c980ba080a8e3c5690ad6123a8e2c5c30b7e1c728e1c239065947060e9814ca37f0a445a751bd86f203fc24951bb8d8e0cba8b0c72d22c146e61bc8492a36f16bc02985d500ee46d6418874d902e1d328d9c12b05f146c61ba85b9075946be2dd81fe86630d7419851ad86ba1b1c19851ab82b606428d4c601013609228d3c55708dd09ee1b0827aa34b169c2ea423383b6021411951a384ee468631386230b450e061b58380a33f272452280a115fd46761e185a70709466e1fd83f907de42e28ccc0e501ce3a3a799c21704163cca8cbc35d0ca21954196423783b6022411b519584be46423d9c8170f65464e02481e6a32301040f44f178f6a1d7e3cf875e9e1f3c3c78b84a11de944a62e29128a31f043c0bc518d8abe1c9422c857aa3170fe407189e0a31345bc395871ca30f0dd42b6856b07611ace35186b30e39461613e809501aa0f928c1c0890469460611d823d07cd45fe02281e685170a2c1508990a2fb19a42d1517b8212125a172c35905c945e63a487aca2ef00bc1c15175804e04bc15b82f6a2e702441f141778abe15ec0bb917190361d8e4288762a2df1b0c36085a2818714d458a40bf817e0054061516d81220f92215c56d01aa10aa8b5c09107cd45a62fa860aa2cf1e94410c8231041459635f81550641458e1ae86cf22c3186438e515f8ad20d74368871ca2bb19b4374515b8cbe042415f41958c9e168c33d866e8327064c0d48194a2b316cc02b839e8e93213c3a4515780a601da8aac6c70e39454e39c87aaa2a31a2409b82f68f931f2442687aaa29f16a401a84ad070d453631d86350e39452e0e581a70af21da442a8818a2931f244268750a28f187c13d51458d8a14a28a1c5df22831a84358c6b10e3920be1bb860101360f9207dc6cf065903e607d80f90389078610d81e0800f16c400385d50ee320bc3b8442b8c5210aa13cc36104f144fe2b68629085d44f62b6842aa2771ddc3dec8170f791ede42687c88e731ce43db4007800e00042d881eca2731edc417c84d10591f6641c87d889ab0dcc26a4779909a1de23fac7b90f951f4609681c48e7f1cfc3fa4009801200042d7839c8e7b1cf441747b98e7a1ee23bec7cd107e1fca3a1c7430ef91dce427877289ab13541c6427586c209d23a1c7430fa144de3b9884f0ef544d6265913386e60e32898c84d0ee10e2e1b9838aa25f03fc25b811c8eb3207c41c8758826b04c409a8026825f04cc0978026a25b04a40938026a2571b140ae8528a25301a4101512781fa0afa892c0fd2247195415f5121835606cc0c85073a24241841f99072a2430fd41fe905aa23f05640ae83e6a23b447488f902f059a41f288fc2d3058a412288ed03320a60b24851511b835a06d40c851198b320ad41025117925611cc4945115a20e244c437829111a1441e88388e1051a21fa889c0fd004e1684160510f851e0a944c7510da21a4424887911197b611644e4510f88a610f4603510da21a308c4f1845517b944364f5910b97f6113c4ea49eb888e112c21989eaa2131124226843717c5441e14782a510c94416383870500cb018403281c4a2070a3c15289a0871f010c1c75101807e047287fc1d106d1) (ReplayFast.packedGroup 6 0xd4a97fc3bd0b5e014c1cf52fd876a16bc8d252fb8ca6126433752f989ca46f297bc5b9075d4bd61ae835f05764bce00b81e6807b00f41c552f18ca6472a977c35f06c201740fe525f8f161e82245c599075a122c277465d8cba497a976c67505620c0c17152eb8afe119a94fc02723f64a7a0bdc0a3038e05ea974c27904f608f40fa85a28d2b19cc34a52638196498a95dc1cf018e4aec2be47ff818e1ffc3fc87e11032103c37792dea5cf0144017807722f20e02972c1670da214a2971c34d23594b8629983cd086a438a882c703220a09ea96fc1cf08aa15f296ec677024a0b9a3ccc78f0f314b6e3cb8852a5b3072c0a98535242b48542bc52d7826e13ba96ac6730d2d040e083810303894b4e1ae815b03894b460ad8330a59f13fc89952cd8c52035421652ab824a4aaa915c339046248aa965c08f25914a469488382a59317dc123526f869e49ba963c435089e111c4e552c582b646ea4d6c2ff13594b0e32a866ea4eb056c93a48178c52461406a827b102e07cc0fa92c1875e10ba08dc1250cee069c3c882e4822b045408d802683df01440f752bf8232063a95ec469255b18a495652bb881a4ae63f0881ea56f0ac48b252b581fa0aea959c49709ad4ac68fd827aa55f0de41bb8526a55b035413d52ab8cee0b92921d2430fbd1f963b587e4a55305840e252a78dfe1c0c952c52b254706d489e52a18e021c0c94d40b9807e02e294fc23b04f11d161ab87950e8a0c8408f82af05ed14460a98510a53b06d4295529983e209dc13a871125314a6e0f8827b253306ec17c52978472461606a9184a52b02b4949c7570f694a462ea928f8e7a1eb2946c1d524994a2e04d8246a4c31b3c120833080b30d74930403980720164013528980ce13b42e083aea50f05742a68190a50b16743375283807607a2940c7fd103949fe0e98190a4fb201c40d52298e5e48a293dc1d3031548be385922ea4f348dc3fc88190af949de09684eea4eb08e48d6527382ae05640135271900e1f72937c15b235949b6089818ea4d7087c8bf52698d021c72933c119031549961e692638c2e1032930c6cb065e497e32c871ca4bb01140f4525182b6494292dc239245e06d48d6525982a20cec0bd45778e8a20642bb525784ba02fa92ac0450299494e11c86ff0e060cc40da922ea4a308e4917924f8e160cc2926c7350b11492e2fb8244a4930744394857c8fa315ac3e852478f8a207a922c1170226009a921c7fd09c549060dd814ca47f1afc1e68512a47b04bc17c523b83ae162291cc6d10a5948de1c992358cee0494271523382560bda908c60f242148c601f80ba85731b2c0af82b9066548be11c8278a45b20143b0522b82aa1afc191522983aa155c2c452278dce1622912c15d0a55488e307840ca443129485e521f8b8a0eba90ec1d30232063290dc1670da214aa90cc7a5104215f290bc75b0f4948568b8817aa427459c2bd5211818e1032907c091018147c60bd91710af547b6362852aa387183c1c9840ea36f1cdc3d551b38076079a8d1c3930791467630f8278a30b18a413c51838e7e1ec28c0c0172371016e06781c480b3016402d81c4a2ef1d043b651758c3a190a8b0c0cd04e9457630f8276a2971e5419050ff8212197c160485d8026007408e485b86be45d242cc55f2295215e33991f090ab0d7c8d9485186c2468a427c3bd236d05de0e58176909b0ddc8c2429785260a5a422c56123d920fe017919c8d871b0c8b0483d86c2470a145c2a3051520e61b59176904717bc8c1481786ee4602405c72b22b908d60ed823487b70dbc1ed457b8abe15ea1ccc36d07310e7e1b6839e85cf0d6417341ef83b207ba0f6c1d903d90f5e1b783d685d30d6417442e386b20b8a136c35b04d91ea61aa90fe86d30d541b4438386d60e0a1bfc36b06fd0e1e1b5838688ff0dc423f439b86da0e6a1cec36d07390e861b683a088f70dc423d448386e2120a23ec37108f9144e2b08512881b1594206476b8f521daa3d3c7a90f4d1e763d4879c8f271ea43c941a79046069a3b2c8230ec91f8e41187e28f3f208c405475b90461d6a008c79f00211e1e3cf87868eaf1e7c3ab474f8f3e1d3a3a0c8170e8120de41c88368fc320e43f047c590721f123fbc8450fed1e2642287888ffb21143fe47c3908a1f0a403c851100d1f5e42887d68f2f21443cb482790aa209a3a2c8550e89201642a88048ff321543fc47db90aa1f6a3cac8550f291e2e42a878a906720cc41e48139066204a408c83f10211fae41f87ea8f9b20fc3e64785907e1e123aac83f0ea91fa642787e88b2b21342ca4737909a1cda3f7c84d0fdd1bf642e86fc90a7215c37e482b90b61bf2414c8590df9209e42986fc8b2b209c2ca476f905616523b6c8290b29069e3b681a68ed71dbc0d347698ed6069a3a2c769034d00463a280108e831d04008473b8e76004239bc7370021134602384d122650c7e1ab831e86430d5c190432386ae0c8a288c5610a21137e2b184de89c3158c27044e38ac6138a205c565081510462b28410881f159420743d586de0f521ecc36f07b10f4e1b783d289030dc424045798abe15e22bac55f0ae915de2af8576a3ff15a48ff4f9183a23e428fbc21d23ed47ae1ae91ea871b0dcc1c651458ad245121c7c373071d46ee1ae91baa3970de48e5518d839e463211bc5ef046d)) (q (ReplayFast.packedGroup 6 0x47f46615371806a4c1c65e5365a6de4d943738cf4a6df15a42b6936d8bea0f829b5c56b0ada0f0c1da8c7f19c64da602f83aaa6cf169c2b5856d25fa338c8fe8cc30b6217541e183ab00be31fa9b2c3f107fa339a9b1c6d102ce0cc29b0c265017d487e034921ea6bf477c34b51558e5a45529aec31105f108de0818236a6b7015c0f653598d6e179264fc08707ea327a9a9c59109010e7e23f800d073d4d26238852f26914d3e3628524a693149428483f518194d0e2848c0ca67f17dc305533d8d0a168a99dc5f507c9052630083e6827b052409e81c4a66b0574296532f8b5e0ef4029839ca65b16c40f7531d8ee61cea96bc68925ad4c6600d83e4a5df07b415592038f0a1dd28d7c5152395359639183691aca1a5a741c021017933f60c48cfc9cfb35d413480829ccf1aac3374e4989ca10b267ec35d19f938d607b864d0901380e14881ec9b731abc3374d658f4e212a67ec26506a533b62848480998b104c9754cb9841236e263dcdcb19fa4d4c1b58dbf1aca020c9aa8d4f19da33142508cb9199e4bd41038225044e31ec67b8051107e16c413487ab226207b265cc2d5197133f66a78cfc9bc7006c05e4dcb86ba0d7c980407180a201c26dfc35d06be4ad26dcc26906c60a9a6ccc017004202ea65fc35d06c217dc99d4c9f8a120f62647c075236a174a645c28305322d32436c5af0ba51fd63fa83d6810732fc1af83610106087c8d748678d56177a427d15722f20e121e7c02f070a45e403a42b38afe18f4237424b8c7a177a041d2c7197e4c641af836125de3a0c71a931d049a0f3c9ad8207043636cc6478db9267e0dac64f85af00a636240ee886d0e720e7c26c80830bd2165c2ce8595040a1924326801d1bae372c11bc4b52371020e98c8db9191e014c39c839f09b207746d9802f06d60d7c1b088671bae08dc041801b0e6e081407b85991b964d0c0768d0e846f36e439c839d08061de40ee835d06c2092c42783e51ade16546df8089046e0acc39b4867a63236e464780530e720e7c0ee8db3005e0dac32488671a1e165442784d903ba323c98c8db900a636cc017836b06be0d84041801b004208142cc873701ee372c25b91b890db00bc3a3826326b1219e32481dd06d603b425683850f561ce42ca87370106213e1ae8361049636e46b7839d0bde100c1f28dbe879f0d7c1b083cf24051d3610c802f265d0f3e977931d267e0f3c6458261058a324a1e7d31d267e4c641e78d9904c20b146f143cfa63a4cfc10392ef1c6a1d34741835f109e098c66483cf01c2219c17f886c909f1d3474192ef1c6a081c98e81dd04c60f3e0179319193e213c1c183851c060f3c733484f805e4cd21e7c0530b5e00bc1b58499109e1a3433786450ca601dc676874709361ce42ca839d079e100c724484f805e213a733ccfd0d26213a701c0530b5e00bc98c8c9f1c0646942e9868d0d2618b403b87470e9e1ce43da839d070a0e0c2018499086e0ff41f98e491cce4d3c73e4e4986be0d8433785990b3a081400d83e50dc23922701c02f265a20c23a6d31d1c6a4bbc98c8e031932014c1de821926b64cf499f88311b261d349ae8cdb00564d229aec25f058a37729adc35f06c2480a99ed3191c064bbc64c83bd0b5e086c6d982071d061754349933ca6b336e466780532691327e1da83c3193d495692a81e89c6b38d498ed2ef263a086c9a0c1e9037a06bc92a531d86be0d840fe801303c938d67418e1926aa36040ed93191c6a4bbc65983b700a600bc1b5824d04c2098c6fc8cf7010a038498e80750e8e1d2c3a787370eaa1ed407580a9070a05a40b684991a6a011408e531d99ee4bbc65980e11bf20d740d781b7040e084c98e8dd11b4a4c9418e8d35031605b44ab4e83a6823a0a9abcd8126ab0964681534186be0d8410d92029d074d5470c85a91d06374499f8da5058a4d029aac35f06c2169c2d29203267b086c6d9935503d24cf402282c71a314d561308ddd058a4cf2977c21d25dd4d4e6a78cdaa6a329cc1468a78a69f15fc235534d854a0a445a2534b8bea45b29a4c0e100e94d1e07087370ea202a29a2c653268703fc26091b8a6831b8c6fc531d86ba0d7c1b081fd03fe007498e533f86ba0d7c1b082bd0576166400e8204a67b0d741af8e1f2602364a99dc08f04954ce604280aca66f15fc237532d80a64cb299ac053265d4cce1ae83612663180404d824aa65f1ed43a78076a65b1d3403b532b80260e2a994c5ef07ad4c9e152829116814c9610d917ea64726e44ca828f13c54c862cb83e4a63f142452c531d8b320b0a963c04907152f8e96389eb17c610e44e9531b8e1e06dc25e84cf0a514c661af8361262f17140348204a62b17d48b55313803602ea988c5af07314c3e272930d80be0eba985c0890bde0f62984c4c32265492e267838e9acb0d741af8d4b8212197c1614d0386ba0d849254cbf997e340a6a2c1bd035e0532681cd0306ba0d7c6ae8d4b05ae0b2c6b28d452603195415e4d5d9a9e0d740d781b704c21b9c9804d4f84c6464265fc04503d232fc6b2835f06ba4ad46a28261059a352a6a0c085016132fe02281e906be0d7495a8d45035e06dc9838d4b04b2098c6a08cbf063a353c3708d5d032205cc51a4d4f808a07a41318cbf1a9e1b846ae5307808a4c1613081e89a9f0ff426a8d4ea60712641c45301831a) (ReplayFast.packedGroup 6 0x15c426e839e819306640648e070af915c63f181a70ae21032726c56717b50e7e2c8858d073d381e1fe80330a6a110c0554c89828612f40258a4107fa12fc28485ef0ad232241e18bd899134e746444a41897e382c7118a410d2605146db4dcf8ad615b42d885af1b53354c8fe8e069af305ac06f937b015529067118e1d1c2612fc2d2849d0c8e290464f87cf1066199a520c5ef273a35e21ebc56b0ada35a48fe8e3c809712f40258e4d097e3a0452084cb1c2e0fcc2d28499070e1eb439e83d70d2605146e74c018ace15b42e9862d08d50f5e25f8e1707ae24942d285d50286085c65843d787860f5a520c0330996385a025c04b006600ac70b838d1961012e74093791cda191c25f85a51c9a021c5208d7f1c2e12841f9856b0ad215b46058c0d18020e1c23c83d100961eaa6bfc0472265306638287131b5129060ed939d1afd24962b5856d0b6216bc6b091fd1c6512f625f84bd148213549d59349124a385a1ebc1431961012e3db836f00960f5a492c3f3006612fc2d3937d1cda021c1b7856b0ad215b460c8c0b181a3004492838708ee11e41e887ab00971cdc2ca804b072e4e8a60cc3f326fa39b49d693a526fa39b42b385690ada182460c8473183a30149d48c1e9833159c2b5856d182e300c60c93a9888211ac72f53a58ad615a458a847316254d269d5870d274a4d249d893a8946f159c2b48539146d4ec69be80330b4e0fd404385670ad2050c65683c307061ed43ab93ad276228dc05853a987ea027c9d4534989364d229d2c3f526fa027c3868567036206e42b48e130a124d2460e853f274a29629d8c3f5010e4df428485391c264eb42d3803301621d5c3da838307864ebe0a18caca75b093492e53aba6fa027c7238e4d1c160ff424d93a98ace06c40dc8569181a303c29a8a55274b1b8c0c84a41a6fa027c0d881b90ad234cc692818d1a5e14245208a6709363474531c38d14c529066928d3326fa34bc28483f50e1a4d242b38569146f14fc60e44bd897e12642668d331a4a0fd404393a5146e12f468e85a700663c5c3da8757148202c251bcd33013e06c40dc818d1a5e142451b8569143e29060b986e31a2d28de38681b90ad2098412c8d17066205cc51b833714814e9626693a4a74f094468453a58dc6094c68b53a38b56461c71953a18caa4e7e07e82c0a73b096492e5399844a46ca8b9c5690ada45ca9cac5690ada30129c4c84310514dee9b58074a497492c2b381b1037215a426a937aa613015c2d9839c9d0f010c9844e7b8ace15b42334e718922471c00e8599230d394e8ef869a9c731ff43b44e1d896e4de26eac05f230d36a60a286b923d134e625985690ad64e6267dc4c9071a1354531d1d113bb1abc8f448978ad615b49b444bf897e353c67d44bfa6de394c2b484bf0dc239ec1fa8da91c3a225c9be8e710a12126c6064897912e12d473848978dc236a42668e7b26de394c284809f0372487424c8e1d0066021c1b789dd0ad615a42b68d3902de03bc44b8a630222292c3ae83930e6e38e402583aa9b531324370936f1ca639ec1fa809f0ad606c40dc85692266135400b8d39031a12440b7931f1ce112fe74384bf1cf636a49c48dd4a7170fcc1c3538985a64e2a6d4d39b1a724e546d49388a737027c2b381b1037215a42ad86e703154e66899801709214e569b78e5307e638746fec4c3071136a60b686e71bf912fe743936f1ca6021c1fa93991b5212fc69c816f01621d5c3da9394897f4e646d4936f1ca60fd47438087097e38742d484a71e2e1ed43ab80b102e64e2a6eac1451ba94e6601880331a7212fc70e4da9849a3a1c92e8da8897f4dbc74384bf1ce2132c24e8e530e1a4d2225fc4bf26f136a61268d391b524e5c70e4da9895605bc9b78e5307ea0b3c8a78da90f6a4ddc3af8e7101de04429cbc04903d14e569b78e5307ea453c70e82d71bfa4e4e0249304a723167424b538f8ad215b404d860107d14e3632a82c0a7174c1c6fe53898932131c26184b1098a34e470e8e711d0e00d48a780ef1cc94e1e2b4856d07c6005489953858dde15ea9c1c8430d354e06983937f9a9e06329bbc56b0ad24dc29bac56b0ad215b41d483ab0b2e006c1f45373864a0d4a78bc3fd070d399678b811093bb159c2b689dd08ce39924eec5670ad615b49b989f913ba10d44f453738ad615b49b98443089e300a9b9c5670ad615b46188439182d4dae3aa874aa5b71afc96d92b6a6cf065c2be532ba6560eaa67ac26903d9330e67d936b0b4e330c66c937726e632f401a937f070a1ed43d6875f0e7a4d9c34691e926ea4e0468084c519ea05c4088538185ae33629bac56b0ad203ac07780ed19e2333432f8496a6e733ec9c1937327024de4678937726d6169c9ba874f0f6a0e1424d86e119e94dce9c1937919e233ec9bb936b0b4e34049c084a126e54de62b5856926f14e0e67d937726d6169c24c938126e74dcc1c25381805e050c63f537f893212b42518d0119e24df632991c6a6f7062c2ad537981fe12429bbc207042e46cc63f537186f245ea661ccc326cb081c669c26103c5330e9b2937126d6169c1c187ab0f6a1eb4898874f0e7a4d9c9bb8cd304c2078c112821b18fe330c2d880511c07174c7018074a6ef1a4c3718d00a6e71ed43a7937499c74dcc67153758ad615b40a18c7f22ae01dc671805126e7))) (q (q (ReplayFast.packedGroup 6 0x1dac1eb82d505ae16442e5821b19a503c61eb810d0ad615a429784d706f245ec16780f08ed717341b585eb093214342c9883f0f6a1d7c2e48411005a131471986918b5e04440b8816f0b9646542b945eb8b9210442f58389105217322f5c3890b9a0dac2868593107e1ed43af85eb1aaa172420885af005a04348e8811104361a441eb82d719a6172a348c5c90822079c020857302da05bc2e586e51c6517ae2e484110a1a164c3d9868f06e21a441eb876b0bd6004c02491870b9a166441f87ad0e7a1f9433745eb8b92104434883d70ed61ecc34783710a1a164c89985cd107e1eb439e87e50cde16642f547e58a1a164c1e1804d0d1a1abc8d282190b211dae3d9868f09461daa348c7b30d1e172420884a50f661a3c2868593042e1a423d9c56b0ad239c2348c5670ad60dc4348868d0a091a46331850d0b26013438287130b9247a435c86910baa20c43d9883f0ed70e242e646918a1a164c1e185cd062e464a333c4c90b9919261a786e88b9b15ac2b68da88b5f03bc07685af0d1e197c07842eb85d60c622e5c56b0ada1daa2d7c56b0ad203ac07784970d1d143644b850c8b5b15ac2b486470c921a3c8bd80f08b1f128c9c5404d8b5616c42d7804d0b2637542d885af009a164c286cd55019308748d9404d8b9210442d785b101920f5c5208dcf078600bc3f285ad0b16163c2ae84ad059e0e143d587b50f621fbc3af874f106603c49bb868f01de11fc088848102a601342e6866681e315ac2b68690819316c42d785cb096a1a3c26289250b1e1264600814501e203bc5208dcf078600bc2c583850f561fbc240850d08fe1ed43a7875f0d5e1f942d685670aba04440b4804d0b9a03222e5c5af0b6230040a280f10d5e29046e783c3005e1f942d6858b0b1e15749be868f094603bc1c287ab0f6a1fbc3af874f08fe12040888153009a081c2e585cd1892013e30481e2809b01ec03b81c7009e013460cce3909c530062e4841114c301b43094a418b5e16c4520859114c20f5c5fec4c9071129862e482d5082129062d585eb0b5e16c46aa821b232520a625684a307ae4df434747e58ad615b463791fd18c51dae6f391fd1a991d360c2855a8d23366c8fe8d468d1f15ac2b68d5b23fa38ba309c10d23a117b610e91c88bd715ac2b683a88b2715ac2b68ca123fa32122c8c56b0ada36f48fe8d488ae715ac2b68ce28ae3014403b81ed0a1f44c43a344bd8e9e1efa25cc49b07e24d0a208cd4f082110262048411030a159c2b4855b098e1022208c409001e32f466184d119bd102600784091a9e32f2204c4091a9e330c26a8cde88134c1c38687050dd10f6625a937c87a312e49be439fa51e4692007d36f001d012e2328d2a801f003c02584c70dc230621cec4651c1d0e5e202930886df2e1c1488b3a83c30e1c94980b083bb0f0c41c416b8b62014410881ec82430f0c3a640f58cea209a079c5f70491037e1e183b5077e38ac44b8ca880ab4a4c1c1404b9a4a012c73d80548157133c372924a80ab12fc69583ef080a0ee42b68bd48097348402a804b1a390156007939b097e348402a8d2507e600cc2d3856d0ad647f468280f109320e1c3d6873d041a225c6418051079e30040718d2a80ab15ac2b683c30756017c641400f897e15ac2b684bd001e34cc6928d3f0b4a02ac68e8033094e3c5c3da874f00aa34848fe88971a0a320c02883c3042201da02acd3f1a66347425385a500663c5c3d587b707ea021c04f81b10372063402a83d90bda17ac2c9859107aa0dbc2b58569076a10240798bef094e16940198f170f560e5c06f873681e734fc6998d1d094e0fd42b4847109ae303206fc121094e16940198f170f62204c4198c5f0ad615742b48d2f06f245ec68680f301be19cc33340df89c2200c3fe876b105205ac2b9854680ab03c425385a500663c5c3d888330f561ce41b78c5f0ad615742b485090a1e34bc1bc917b1a1a077432480df0d1e1a442ca85eb07a220ac40080f509be13841da8055073903d62b3856b0ada30c429a8a6081e315ac2b685b10b5e34148fe8d2081bf192433340d994be14d461240c994a214d45fe40ab87ea15ac2b4856d1a7234bc284804b1a423054602839317b1012e2b5856d2655003e25e800f09963062007c04b097a12fc70e8a4106d6169c01983fd001e02ac7238e570936191c1c387ab019216540ed939d1af903262b5856d0b6216bc6ab91fd1c4d02ae1fe8033097e169c1b58e1d0ad615b40648e750156129c1e1883f0f6a1d3c10b91571c5e47f49738d5a81930ff4019849b193e1f241c340ab9c3a4eba007c04b097a290425f8e1d001e391c73a8087275e387407083fd094e00cc2d383870f6a1d5c0558173260e37ca007c5910b1a012c25e8a4107fa00cc25f85a70aba126c1c387ab0f6a1fbc3ab8c8918e2395c0a18ca50786032471a847b0902003c00680f101ea4e54309839f1aae104406f857101b20f3c0568219049a07846e145718fca103206fc3fd006605ac06f80aa8823038c4e4439f87861eac89883fd0066084499681ed1af21d34065811a81930f0c1fe80330b4e126c1c387ab0e7215ac2b680c9265e389c8fe8d5704224b9a064c3c318e20ff42ae8e4d0c26143435e83fd0066169c24d83870f6220cc3da87570f561fbc39c85910cce1a3c3488827105620643f180c90822) (ReplayFast.packedGroup 6 0x1d2671c0370179330e02f83ac99430a7c57d473d80a21eac3da87ad22621d3c39e8e0287b3025c123423787b208da42dd1a125d1046e2b1811a8b1f168442d420f806a163a038c20f00e11ffe21f87fe909b0d844264c9f8b6a22a2347c1050d1d15e60e58578991300cc9c545938b4e164a642c35d22a931c60198f1698df03448824c638196499262fc34b24a1316e0aa923e8fcb10f48e1413382661f9251bc543146d3116095935c987f12dc97c4c01869a49d25b3c1d5250d20fe1b5883e9047076c41147a98e521ea2502c03b14092ad612e92ca8813043420444c189824bc2559c569225503b60768d6283bb169c0ee4a638a2a0f9a0c3c045030e047207cc0f9023929862da85b70e39295e33a82e494830d2c11c9362941315ec503d2b9081d281611481e493d7057429449258b36177a245c067075506ae0d981ab031904c600e8131091522a62f885a2909f16f41d6483380c60712418c9eb1062278421f8c069063115421d89d8905320a422a8453088e278a414c82913fe11244f0482988ae112c61147e583ee0be23b5c29d054a2bb23aec4a7095a3faa35ec7e50d7a1dac1de875c8d7b1f9435e8ef107723bda3f2c8290ed61f943ae48298d7a3bba3f2c76b078a42aa3aec75d21811dae1e0876a8f671ecc1da83b321e91ece86f83bf21b11dae1e183b721ad1d761e283bb21611af635e8f0b076a3bea35ec3bf07663c02348c22923651a3e0dc81b70cba0b02333c3750b8a45ba2bcc5350af1192e2af856318a5188631085a28c2716240d481ad0a561c2c89e45ed818e1114307840e8bd7026428e83e68bab023c12445cd8ad24aa22e5c1c924b116b639092d48b2b395c9c78d868b270ed4904450d8ad615a42a085351829142e2b3856b0ad2295c536853314dd0bae12e80bc801f1724208810d05d61724208850b001e03b407880c9193a0ef430984110b26086c0208cd319be04340d881b91bc2062c0b68a048a17003c076850b0192085c64e450b840e464a175c4c914c5003e00782eb0a16086407685c90a1a1042285c2eb001e03b42e484110a16143606482d1192d142e01780f1076a169c2b9884e85d70bac2d68d4f01e20ed42d380ed0b9210440648573006a03bc1c287b50ebe1d3c8ab8c7f0dca14340b7811085d70854007c2eb26ca003a26dc25504f10bae2d685c909b6104407785730d5e003c1038d4f01e20ed407682eb006a169c1c287b50ebe0324088850b042e325a285c16d0596333226dc00f01da032410b8c90801f353c07883b50b4e03b42e4800f082203242b98035109e31fa007c0ed09b6003c0648c90801f1724530800e89b703c41da804d0b4e172400780310ae60e143d6873d0baa174c38f87b50eae1d3c3d587ef0f6e16b4077810d1a9e198c076836d0ace06c40dc856d0192086c0f1824d22ae316c28584db098a32c40c6816f07fa172c5038a090166183c22092ba89b71c7c2b5855d0ada2acc55a860f09b64e2496a450b8fde192c240850b0d7a32c42ca84c5115116b66a780f1076a169c1ec80ed0b9233c400780310ae60e143da874f0b5a03248ab8cac8b5f1fe442045ad87b2032410b8cac8b27086c0f344778e424b62076c5c9082217342f58d6901da191423b868d0cdd11de2d78d530b4e15cc07883b501da17ac6b485cd0b92164c1c287ad0e7a16b46ad856b0ad24bf42f68c3f08ee31122f6c1bf0e261abc6a482f906022d9a076c57301e216bc6a983b50b92164c2d3838501da1ed43af81110ae603c42d78d53076a17242c985a7070a1eac3f780ed0b5a356c24085eb1ad21ecc2e685730ace14d429d8c0e8bd715cc07885af1aa60ed42e485930b4e0e143d587ef0b5a356c076864709020b5c6a685eb1aae14243738d608bd715cc07885af1aa60ed42e485930b4e0e143d5836d009a15a42b6938f1a86076c2ca85e904c20fa400a81e88b9b17346b084c51ad20b5c3738d4c8b9b03c42d78d53076a16b46ad85cd0ad214241f88bd88b9714249a98c9e8b5f39ec2d68d5b0b5e130c6b080f11ab2172c2e6d36f1aad172e2b4856d080a14241f68c048b5f15cc078856d1cf635641dc93871aae10145ef45ad8ad615a41bc917b1a8e16bc25a85ac8b5f15ac2b4837922f6351c9be85ad859e35a2076c56b0ad203bc0768d5b26e2351a2c9c0350821164611c92e28ae74c0c2b98591093204342b585690b2616bc25691dd0b5a35a22d7c4990ad615a46a98e130b5b086c97984908b27126408681bf0ad61c4c2b485ad1aa6164c70945ad893204340df856b0e2615a425691dd1ad2164e1bc917b238e474417b85990bd916462b9930309324df4709849926fa12a43708e6c8ae74c0c251849f094a388c3708e168a1b32c41ebc02d22ad03c607885a70b9a012489980f10b4a0f5c2d3866681e317ac07884b30d1e130c1b9859107ae16b424c850d0b261724208802d021a464c2b9821b23a115ce02485af1aaa35842b993750eba355c3f78cec8b2303c426485ea8ae716bc088817102de07a42e5825f0ae503c62f586910d1e12d4348868f0ada15ac2c891fd0bd6172420880f109623582348c76b0a1a164c2e484110bd617341b58499107e1ed43af856d0ad616448fe802d0d221ece3708d608ed711c42f585c9082204341eb84d70b92104416b86e70b9516462e484111aaa)) (q (ReplayFast.packedGroup 6 0x29dc56042dda79e188c390861b0c3a186456188b915e2168c9a18aef0a7a2b242ba867310322bd43ed8adf18c62bda16dd3a5279a188c16e861b0c321c2c38882db05fa0c2c7099233026622e45098c450b464ef488c8d5302a22b9216dc6650e420b6c53c8a0f142619d434b8849104249d47c84a798cca1c8429f8a7f1d550b6e332861b0c321c2c388812b0622311417b8133055e0b6c4418a130b460f6432a911914e70d4c82b42db8cca1c8429f810f1d56441440e88b90f12168c9de82da85bb1c843118665279e29cc53c853f1d560b7453fd105103a375456a4a79941a0a1c50942dd8cca1c8430c86230e1614fc0878eab220a207445c878923ca4ef416e4a73940629e4539853f068a29fa9e7c30d061629e29e6c623159544161859104a79709a456353c9a50608b29e3c5990b3a18aa429c56518b61afc429535f8c361864311935f23ca4f1614688b2a7872bc457783cd15ed2b2e5798acb051a260a56fc48715652b6e55f8adb15b22b7c9e0c43518c50f6650883350c321c2c1ec91e5277f0d144414a11868a0cdc50853bd866a0cfc1ec8ae494ef0a1c53b43d9856a0cb41ec832ea777187458048b5916a47929dcc54116312b4e5698afca76b1864385815b25a20cbc12382b527694ede1a28aeca76b008c8f253b38c5a4e929d8c20504594ebe9d4822ca75b054419f918e90a7201c42953ab9f6215fc7d653a98b6a177a9d2c5f10c1518863128620a747074439483050afa1a7440e539b8032008c06053958cca043c0518f2aa7170494701469d90861a7433192d4a71307cc035516785fe459a461c37906ea230c96b88b4a70f22e42d1538386f2197c2d1537d9196168a9bdc8bf0b45231e46385a28c47187c311860a8d3b19dc092870b0e221ff43c7869ca6f310fc9bac0c724111a7627092ab08e20abc33046998d3a1bb434c535f90c6168a9aed35d05024bfa9aecb3f050626da569c98b051a2b4a9adcac5051a25f2943d287130d4d4e95d828316954d46579837d0e16183438884f90afe2bd41c99209215e2b5429b8543062248cc57b8a13092627aa9a4cb4308762cfa9a1caf108762bb22e5c0a70b954cb60ae818c830f03f42638186a4c720843f185751d56498c298895907964aa44e040d781ae0712995c1cb12b12b2639086650a7a2b2214ac56f05294bfe59f8299132545e64219178a34b07441a291a495af19d405982b11ac221040cb878b14ad29d634e86970cea2b5c2e88a74a4eb14f429f8a16852b0a5493a52d9814e4b6297cc093048d29fe1438dc314fd4bce62d9271a4e2318a978c52d036613ba974c0cb2413049490452e7879a425a96dc435088e2e72554ca9f08762aa2904c3930cee4822580cb01159e2c8c2198b16959f111c56752cba0f6419c1da905c8f671ecc86783b921652c065848b01086a2bfa564d35f0ae929f653e828715922b1a53eca7d14f52b3e21d8b0e94fb29fc21a8a7c95932b2421a8acea577270c140899ca553154c912529395de0a34563528f95e20a34564528795f20a345675275930225fc21a8986a4cb187423352438ac2490a92cc7210af949460518a14852b110c2278b0e84ff0a549289259052609fc4c8525992f60a1c4bb5251852a25944b3828112d50a569288295053e0a245615251a6a20a641418a869bab210c6ea524b8a82028c7be5247824a1382699c4531a65490e1ac92daa47f014c97f9219897a01d27bfcf7f0d263e02699c5cf1a65484e74b8f7f07863d7a41ac633106a1a7289bc453226d1ef63de8f16a413490c20751fd860a02ca8f7c37d0a863d8a8e4c7b321851d262818b308e7701d43a4873aa38f14ac29281612371470e1a18dcea34b15048d251b58e52469690987a8a30f1c942be517b8a9614aa8bcc6650d2d459e1a28dcea2af06842074d79991635e456851558692290a89bc5cf225544c621d8dce97972f2c2e78ba0a2571c9441b857ca20b0d146e150b182ce057c24a482d905a44c478b4ad193122b441468afaa15704dc17c4f399d1a3ce41de8f3aa04b0f0c4be500d854a25fa7fac4a120491d663ac80e89e2f16cc9ad4f01a0ba3b6c1db90669aa7043c8f74ca1852e354c5408ca113113bee72680690c52213a777c30313453ace14d829d13793a0614d829d138d322e645829b053a0a144c84e719ce23b841068eb29ce3085c1058ff49c7338e414d829d136d355e04880bc852f355c14b829b053a25aa736c1670665393603482008ee316c40b587710ba5391e7818f19076a3be271cc9d505322e92645cc8b138a0a044cf4d579aae0a5c4b9475d9f9e1d747f74ae39c262b8c17f8afc9c6b44dc0f647bd8eee1ef48ac4e2f883201a41d64e27a48e15f270ec36927061e8a709c30306162b52703c1d11ac1380e1c984e29bab19d434b4dcf83a236f26e1cf9122ce1ea26dec72924321ea26d4d1b500e935f6152898a9af335e4148828f12f535e656182a512ed06260c480be9ac7040c24b4d619ca615f26adc1f1188902ce33a869a815f02cc00180ae9a9300bc6a44d5980be46c26abc299052a2a6a6aac2a515dd354e6a9897b054225926a9c2a3054a29e26a4c07522f220e26a1d1df0af934e6806820b1e3134ce38f86750c661a6c41ac843106920de40f88370c6534be35b85e699db023c05e450f805e0f0c028816b0a1e) (ReplayFast.packedGroup 6 0xa941468dbd066e2cf25b2cdbd066e443c4da4b3996ca0a9459c50578e5246923acc7590af50b6e39082da92ab0a3c4aa4eef82121252713d0c321b20edc7864b659c4e2d924d6c9ad1dde271a4d6c30b1359394e5f188311391306633b8393024a3062514ca4313570a44514498d934626344d54e2785222cd270ec63527512f3e0e78bce9c0f1e2c9554d618e46381a5e7c72108aa358259bc675166d2f260d4858896b7234c146890496b31c8c38f89c496730a3459c498d851e26325a5c44f08b22d1e5aa828d17652b6e70e8ada938707244e149fb936e389c4ea499b93fe27ec4cd499d968e26724ffc9ff05220a345e44b4796b60a945a549ff968e0a945ac499d933a27fa4fdc9bf051e27ea5adcbcf051a2d6a713c28f13252d767138e5317a60a345ae4e53a20646fa713ce27140138be4e28a7912c12d2e1488b4a9693074499549c3868a2d224cec99d051e270a713d103138d38761528291167d2d46009931295b72d441468ba495a72b4c56d8919088e248a709c70b0e224bc26ead07d1f5a0b5c829486d876a21b2631c3b51f4d2f2e19f8b8297771c9c1b443c99c4e0f225dcc2b116e12df6391836896d712d429448358b9e1c7c41a4acf959e2e1c19f8a42969f1c843918bce96931c8c70e4b438ce619d45be49a18b7a0ea2065cbbb169a032c4d04af7859640c257ad0571f4a0b3c814458f8266163a578c30b16d52b7e391872717fd1ece5b28bb3179e1ecc5e14add8d324b545e58bc895b710ec21a891695a724b449b8433123d2b461a28337144d2b3e1a28337147129ce12c833084db1c6438587170e0609b2503c5f907c926ee86e83b7219526865dd8bc916ca48245d247df8726103c3ef87db0ffa20649b38e02932f023404581c4826f04dc4cb861f052e0a52031c0630759265e09b827e8fbb19cc1c9915709c5186615892aa84db47141024137a74a0a54388861d0c3e186c30c813713424d7427c83a913763114188812b05ee09b414c828115a6265c4cd85a3072619541858a0720dd09b630c861b0e2204ac17b9383055e187c14a935d0c3a1c2c381860d04da2b4c4c88b43168e168c21f80c707260ad432a840f16761f7419e879722ca2d242a58ab306a61ba2136c26d052926ee27c861f26ba18744dd829905022b3c391898d132e266c33a938b0ff2210496a8a078c3e13fc33289989377187c9ae861d0c1a26ec4c88b3516864de45a349bb8c3e4d7430e860d050626ec4d189bf0196482421989b88f031e8c53c41378c3e187414a8711134229cc622831104da2b4497f81370532265c1a1830b226104de30f89910c3a2d0c22180c70e42186430d82950c1a04dc97f8b4725be0e4c503426d8c32186c388923327060abc0f5861d0e321c2c38b860d05060a044dd886f0196476c15a89af067a08c413687810f2e459418f89c102a22acc4ac4a73852a29cc30f8ad10c3a4bfc56d8299159e2b344cb4adb8e42187c30e860d13222cd456d92df060619d427a881d22f22d12539c61f052a0a0c14092bb134619d418187210c3a26ec385860d136e10ec53989bf09ea26f4332926310921a5a56dc99116862cd456d934916952b6e9ba8b4695a7234414c886495a3267414c9352959f0a64182898c959b0d0c8984abf957e4b6c5d4843b17352afe5dc8bb108662e8a4d0cabf13420a645a74abf85060a044e347998f320c7a53fc54123e129f62fd928a8f6719d456442dba4b219cc7294295852a0b6c3d985dd0e221c0c18b86b90cd229f209bc7110266454409b884f270613ba53ec2db0c3618649af938694ef140c5974a758b7a38ba311c5b50bc50a563118ad3052a13fc16d861d052a13d438887b30c464a1c45a8acf14ea311410f821d14fd29d63118a7d0c3a183453b8a7494ff0b6c30d8623116a187414a84f5075207a402484670d7929de9af93a314ed29f657a8985051a2b32539c0cb0876482214ac623052a2b4a1ecd29312fd0a56311829505b622d4565861d0c1a199427c83d91c2629f21ecc2db0f660a54388860d0c46187445a8acb0cca13e453f92330c360ea41ec830b11722bc457a897b23ca0e4c21f865521b20e2455f43d98e2248cc0998c4503ae187430d84f90752188c45a87030c6e1624568935f223219542ab83d914e52b465788af512f60e4c21f9066957f10c45618af115de032c9a84a7f85fa0c4453eca7d14eb2bc44bd843f14e929f63918a770cea1a5c424880114fa4a3c146938b159929f64c0938b130929e60e4834506d129d65618af115ea4ba456a48b5a6b62bb23d9c62304fd0b763d991c885b74ecc3118ad0852b0a543118ad2852b188c94382db274a4f3430d861d0c32188c388829505fa0c2c7099233158622e457893830b460ad45728ab315ee2bbc2988c5b086a49c214ac2dd274a4f3433282db0e4218743118a7503a20a549dd857d103a206442187db0d2e16b433a88b515ba2b7c56d4a77957e0a344bc4295a74a1c44095831105ee18749af8655052a18dc83e4a758cca18745788a7515aa19d45778435159129d630d86191172168c30e871102560c4417b93830caa2acc1f093c320e90b769d293cd0cca0b6c390861d0c464f3c16e8a7703a229f42be881d108629d253bd3cf15aa4d0c33a8ac915dd0b769e78623279a187416e81d114fa36f419a8337276a)))) (q (q (q (ReplayFast.packedGroup 6 0x4d0e90f827b0c52268287dc49b094e43ea55ec11702260d848fd81c502b2491254ec02723f6017413d475d971647cc3ae4975953a25d41528abca65301f49c45313825605328ffd1ff1fc14bfe329848ea5d316642ef4eb3a5d23acc1528299164d4ba697489bc8ed738e44be876b16154bc6500829916614ba64fa829b13054b4e2e7869a9d672bcc7598bc297172e2c86752d195fa3a045e95217839a03a490b8368a59722ec01340638b32018a962c5fd07c14aee3d187a10f1e1e5495d82e4a55348a44fe844d13bd4a4e2ec916e801f003c25f52638bba4896398864290cf16e42f145b58b6a219a8ffcfc9076a3f4a514d2cb1452418c1d9906c80e300b403848578a62215a5a7c71f169d45ee362917a82631a0409851138d8a4aa2855c689215539362e28e4c9df70d3c96245bf8b7e3bea86fc419109d437631a8622a1030ddc8d0507587fa0fdc7a45071928e252c239894093ff2bbc4ff8a16a0df2a94551844d153d405e1d983bf21293f962de841f19853ebe2a288110f5d3dc61f88f709edf14ec2a08c4094cb29947b74f7f894a3d825c5d0fb09463fba3a9c7e90ea52e265c58b89086e2e3a7b7ca47149e10dc5224f4f8b7e07fa41bc725106e15ea315c5bd083218aa789ce8f07863d0a74ace95076a3a6a777c3c3076e437a754c089265138be1b78afa9c0f47fc99d4dbd894e126c7894d3384d2143a5e6cfa71f6a12847d7450f8422143a5b2cb65095a128c8404b65a0ca129482f4b5996b23a8c75484a11d5d2d665ac84ad09463c4a5accef9094a3bca5aad2770a092d2e82e8edb078641ea59bcb371dda3b941df8ee8966f2cdc1e283c321152cde84783c121412ba632f8eee947328e451d8aed06822e0a532ca65089210f45294a6594ba10cc5324ae78a6a303256ecbff060a2da251cca39068e0cec5734a39942a0ce45194a29a5960efc1dc905893ff0cec1a38ae891530d045c2484b820612421b7c36f14460ce451c48359fca12847e647b38cea0b8a3c0cc2306fa311a34ec3b71edd163e8098ec50782405a270c76502e90dbe1a3833b15d50ade11c815b06960cc2065c0ff0cc1016e09b860906de1c4462281f9062248cc09580cb00b6075c2f89075026e1c6438b8b5d222a4ea431581df09f22b6c90f84ff115244cc9c18b570caa0adc2c780cf0cca071416e8159013204742bf90f909c228a4087854324c62eca270c2a5051a0c2c5aa90731e9d0dbe09b86090196016c2f88b5d275213fc5ab866506de4f1c315866f0b7a2b6c1c4846905b90dbe3818b5d0196016c0eb898d09fe2d5c33283030cea1c2c27c899b024a1a743c0836f05624aac3c8878b100221042708add08e211cc38f8bcd0a96149420a85888f030c0c152828d166e2cf442082b11c0d1a765ae80cb00b62b6c27c899b026e41d44c684ff07122d5c3328303222a4a4c310869d14521e0456e871f1766028c1be91ef0dc23d9a3c0c34d024a21043c58a57055e09648f5469d86060a94391828d145a1a743c040cb826e182406583110e2248cc62281f900b604dc5ae91152752077c4fd88a909fe4c8c8998655234a0df43329065219e0c2c2e789c4819704dc304813700b626b45ae898d0cea2d6488a907509fe4c8c8d2866513f60e241be80cb0d2e271442587a71c5e4a4c2ab8351244a064c0a28337209d032e4fd93230892183441a89fa80b704dc30487b306221c449198137222a31140fc860d20ea032c09589ff115219544ce8b4b039e17c4315813316ba4ea456d846f226e2d941858f7f1766028c514821d00b52d965a58f4901c2087476d4b4987e641c24ffc7b30e2231140fc83112466032c88a88a90caa27fa02dc7190e161c5c38181d306a247043748117222605fc02d49ff826e26745ae860d275227ec237882913fe0c2c4e285cf226e43d45a482d306a242824ffc9fb1052267486e89fe8f67032c5b2899d169626345ae8303039e1c843068adb1b7a15f4699836f103a1ecc158878f25a52d964c680cb0c1a26b44ce8b5d13f634cc41489ff938a07445b240cba22a17c438880cb0622311491982b503f2168a065cb5d133a445483a8137131a4ba494989ff169619d41818721039e15f440e88430d2e19943068adb1a6641bc96884f5019527fe312898d16ba4ba44ce83030cea1c8488a85f120ea04dc3068adb08aa34cc96f881d10861a5c2d1866525261a7483789ff09ea4b42974c98d135a267488a8b5d20ea04dc30689fb1a66271494992591052459a771cee301c23d3a6a1c7211a8616b296dc5f9082a0f82969d2ab09ea27fa968d34d17851bf61ab867506060ac437e87930f3a295c95dc19d06414a4e38587170e22074c0ad834b25a2062c197823f022e044c922912d25a601840698c45278e0afa92cd25912c129fe0e78a7ea44b48944da528f90ea10d44394a7f814629fa945cf4901c23b6a93ac3cd1ee149c687f92d6a4c70a441528b412392028c2a18f230afe3c9a92cc95512b1489688789ae96731554374498d96722632904c345066e255a8f8c54d24492cde146872325aa2cdc34b51db8a6e214a8e4c2a5052211445a051bfa18615fc8664b57a69a2f0c1468b56a34b26f44fa828f133145e60e79258a2cb07442be51578caa440e262866ea1bb27ec23785cf20f541d61318136a0df0a348b38a2c9b7b) (ReplayFast.packedGroup 6 0x15942af8787005e00cc01a82630c62116c3f387e90e721eb4907837f0942130a3c3c0050b4a15942af8e7288c316942b2855f07d639cc1f585650ac2157c00183d51bfe1f2a1e9c03309961f241c141898b4a098c67283f9006611843d7838281f700142d2855d08620f4c1fc83f707d61e1c3f58e4b18e61fb42ce85f30be217dc0c48de9160e03ec7228499095a1b74691871d09ce46f207dc5a5160e391407d8a7d070a1eac25887390926483c2728e2481f70cd46bd8d9d01f60c742588b8c960f0e0453ec03524ba348a3f6cc730aba182c39686e71bd21fb453e865d059a367253ec61f156a2c1c6bd47ed8c1615943f6861f0c3a186c55a937b049e35ea3f6c60b0e5a172432147eb8082355a3c3c55d19ca317467985f50c161cb437386d519ae1fac3c387ed0e3a187c53e8cc7160f093c14a47ed8cb20b3466547eb8e5a31742ae85630abe186c38e85c10d0a1fac216809507ce298c2a5854f19de128461d47eb8aca158c2af83e10a9630c23c3c3770b450f4e00285650abe10c43c3845b0c5a182c2f4859d0bea1fac05f919f07a51fae2b0855f2452444c60e43d38b4a15942b08ce507a61f2c3db87b90f561faa3c3c5a50aca15843f387e90e721edc3d6920f070620e48a7837f0052000c01984a107aa1e1c6ab84c399de130c6708c7d0b324c3a3c3cca30286348a230c5650abe18c407284608ea715942b080890bde0f6a155cd3d0556353c66e42ad8c16187439686c50e3a1a0499e42ab8ac2157c1558d1b055a1e1c3a98bf717b6029c1fd8a4d0aa638523a9c787086248a48cf84312452158405383fb0ea6292a3c3c5610abe2bfc5838b0907f61d4e2a58e14855b00c42b2855f049a09641308d771bbe18c4072808502da11843a980a8855715942af8045260e377c92e824d04b235dc31880e508c21fb43c381e7040e0aac156826906c635449928db49d0b165c3054d3d877e0f149638c9b1a7a00126d5c2d51b6934f60a18d1b05aa052c6da4cff89ca39123f5d20f229e0dfc25084c2899715942b08daa898733bc65d8c3f19c112ee2b08be888f712ec8e5445d897646ba1c0c4a1070a460c110c5610ac6191c23d4009806e0022021c1431a59001600280431c420fe403acd4f19fd010e0028389241a130c67f83fb1cfd00161c08e21000a00f465a4005808615942af9361000a376402187ed0e9e039c1098000800b010c0a58cb504423a1403a8005042e2a7a03ac22109963a12002c207000a086c6b3400580861fb43a780051a7a052c65a802d07023884028807501c6483467f4221800a34f40a58cb5005a010c2b2855f0fd6081c1108d6701ce014422e80750e9e1fb23f5c14b196a010c2b2855f26221eec3f5936181ce1172988c0430ac61adc9d185e51ace16e48ac8e3aa41f15942b193108997010c2af8565099539ce1c187ad1bff1fa42654381800a34f402180350ac2157c7398e7f09520e043d888130a8e05a40b7817119fe4d846ff4e73808615842af8bd90a962f6a6d5c08707a9010e0218e2107820efc1d98cb51d0a38ec22fc5b9261a08a427d85e48087001469e803d196a0f141dd8e851c7616e41c5801300860ebc67f84e501c639cc22f930308f9117e2b2855f0fe21fa422f862d0bbe13cc1c4464d82de151a23ec5610ac603bc23e44cb8c62116a002c0051c4235fc00284cb1c410796029839a8013024405d40058aca15842b1855f008a4f8c67f920f27ce079474285a727ca32d4318845b0fce1fa439c87b70fde1eb41c18003000a00241ea8e3b1caa0dd402f8091004e03fc07e8e731b56193424153e583ca3a1410b93e483cb4f8c67f804504c60794502820727ca32d29f3c3c127cd4f8e9f193e7828632d29f1c03307f201142b2855f27c64f94071820708ba1fb43ab81e5049a096499c8d84a7cb011401793e30aca157c07393e500ea002c0288d6727ce33fc1fc845d0fda1fa43ab87ad015a07741268e85043e07929f3c02f01ce4f8c9f2807500a2359c2b2855f241e11743f487ad03ba3a1410f91d6a41f01141fb83eb241d4f9602285650abe1d2c3f5845d07f20fdc1f58cff241f39fc72a8263030a483a9f1c3c1226a38829f0c33713214f7e12c92c88467094c18e826904654f7601580748243014409051b583a246d2729ce5317c62f6c2218bd4a7b719a431053d986be19fc38e53d78c0a168a9eac61f24c5052604d8148a7a701a49e9501f8bae168a741c0171d0501960328204a037483489a818c9d8f406c80f83bd1d8d49460529250a7a717141d653bd8c3e451c9de8276a7a3165c2f2522d8cba0af20bdcc5b245a05ea9e7c15302f54f3632d86570e390996340871d0cb613ba0c4c26503114f0e99d882f019a09e29dec0cd04914eee12a93b5844e078a101c5bb04051ebe3f587aea7671944327871ca74708848f3538b8d8e0cca9c4d16b0d9e180419853878cf619e42d153798c0e168a9bac731240219e433486b8a6cf096494c535f862a21529adc67f1ab54d4e231861d0e6a190a9a8c4310c851236392848ca34b0f7c2174a8f813e062a246c1cf08b215f203dc6e7031901e6246852c800301ec000807892d725ac5478973051a2a6a5abcb5723494d361d489a12693170438e4adb94c2177a543c303131927ee56d89fa92d725ac152828f12cd25ae543829112d5)) (q (ReplayFast.packedGroup 6 0x1fa49d9835f0106319c6308b7f05c20514634419f800a194c24c855d025a1fa49d98c7509460e2463640f78ac2157c218842b227a187407b84f917ed03de24c80050b6a03dc00286530caa19140cf8389055503de00286530caa19141df93031c12365415680f707de337207bc5610ac638247088cdd01ee120c3be84ca855b15842b18ab5241a38247088d7701ee120c3be8752833f15842b18e511b4e39bc07b84830fe61f343a984cb1b062ad467c418986ee062209ac161004d001609a85610abe001453e4039884e10a438881bb09dd00162428039026a00140cf837907be2c1a0cfc5630abe10c421384e50fd5001624280390862001489e81b501f71b142964005890a00e409a8581055a126407d855f0c3a00141c48bdb055613ec9d4400580721c2c99a8431090a04d42c0804309d60dd42598489000a1124385852f055a04d437b819f0336157c52d8b910c42198415793ad067e452c3b0400580721c2c296816102ca121430e81350b0210c402183a506ea0ab424c80050abe009c1c48781008a38442528d1a8b0310c42b1855f17e21b142968c17036a112489e861d18a1149e21384290e164a72259c5250a4e1c2c951448982ce48e2242c135055a00142af85650ac630c427d866518710ab609a80390aca158c2af8489055a30c461584850a9e4d3a156c2ad091204d401c855f09ea121e2188beb127e011c30e8486891304d42b085630abe312c27a8c40890f311c2248c0e87bf121c31042ad8ac6157c09a87ea81231cbc04842ab9ca20fac70d413589f20aac2a585610ac62fbc60a85630ac204d2155c4f90ac2158c2c0803908620aac9538612855713e44f440918a962f248bd4047884e44f427283a3036a00fc29640439c26109a01fc6c90d9a168a01ccbe709f22f9c02180fb000a157c01c8e79008e386c1fb84a7007d011e01c80fb17ea010c07d80391cf200142af83fb012239bc2598c0f226612ac0238d368123157c02180fb007239e41fd8be7000a127401fc4f5181d00e65f3803909ea0e2201cc37717ce157c0488043000a10c4156803f0f0e15942af8c070ac230741ef8be700860ddc002855d086213942448521090a121c6078621171a129c2168d3118ee33cc0d6918b007232ba01fc5650abe301c2b08c1d13d613942448485090e303c1558b8d094e00fc69849eb8abe1e1e27a8c0f0942129c73542ad88620ddc0218be7012215942af8c070ac230741ee878718da15942af8c070ac230742ae826105591e1e6368e150abe1e1c2b28c070ac230742ae8ddf0d8a1ba48a682ad0e06308c5d88c0319ba05cc52d89eb22363922601c5650abe301c12e91850f5f0a3c5a9409197ce300c1fb83fb18524834048933b262a17d463683770f5d30a69638cdc98074b1c0218be706ee38541fc8cf30bea4c548b68c770f5f15743d74be797ce2c1a5fad20d19f12f9e0218be697d310c40eb85030b122fd439a844918a92f9e2188be183ae1cbc2c449e98aca158c6018be10ac6159422589e8971b12b42558e14870316a41c04043808615842b18b070a9616062c08c14960f158c2af87eb8fd6305a418cbe7089627ba3f5cbf1089627e23d6c55d0b72170463c871c8b032fbc09ac44b13ed010e07d85610aba157c21885f5026a010c3f583e107ce005404a838b1c3631b4418842d0f5a160453ecbf713fb307422589fc906315842ae855f0e061c2c30e8adb09ee1fb65fb8c1d0892315a3f5c135097717d43f34043826a17d402184bb0fcf02641f34043826a00142b0855f0b021f9c5fb83c109ea310425684a1008632aa3f4c711083e13ba3f3c1350aca15842af8581186a06b421884e5096210b430e8c57183a156c22892a8897704d42fa83e10976139421887e703821c6421647e7897613a42fa855d038a025453144bb826a17d400285610aba12ec263916b07c21f9c2508c0d07f22fa462e83b30f5a33823f3c5610aba31d467787ad07f238b41d98bd88f5b13b421081c48977001409a85f509751ac62b285610abe30d42788c28897715842af916b07ce025425d8d2d19de12b41fc8c1d09e2303225dc5a90942088439f87b109760fe40198386897716a42ae8cbb18ba00d40e2838109da0ecc670413589f213d425d800501f617d409a851b0a2a1ac42508e6f18ea0ddc2ae87870dba1c7420f92768d6312ec07d85f5026a0dec1bb855d0abe303c1fc87ad0d6233e43d7c26305591eb62af835d18ba32fc63d8c6518ce2e5467e831d18d51ac61bb85f50a36157c3c38c0f0aba4534261cc4708922faa25dc0050bea04d428a85650abe45b425d83f919de12842a7854b185504d627c87ad026a1ebc25d41358f5a001407d8515098637f470884a51a3631b470d851b0bea15741ef804506ee1e1c09a84ef0b72107c35885de8f5f15942af9109186d1eb626184990a3617d407d83891c3631b41bb855d229a1e1e2db86810b45130e27c84f50abe303c5f5844b13e512ee2b2855f0a96301a230c8311ca5116e27284b10a2a298c2ce848e86ff204c2a340fba58e03ea155c621084e10b404880d3004d06262fa85a281f734f4155800501f60dfc1fc83f704c611840c485f50b4a33cc22d8cef070200bc01a8c7d028632ea22dc51514c6008404a809918ba157425884bb092212b42748cbb028207121bfc0050b4a) (ReplayFast.packedGroup 6 0x9ea5e4c71d0a3e2a2a5e3c6dd0daa1c725ccc05f007602025a0c413267526564ca8b41051226e25cac3f913912a2e9e6849495132a541468a8892df2a2c4b74b8d8616373a5bfc34b24092dee17c86898b821a2498640f782a215041a080a701ed2dae27a8a9894cf14cc2a0853d14cd2d962e0867d26190f1e1be83c6969b17c42f9871c95172a5c1468a8a81af265c06b4b498c5a28b4152896e968f187c4f44b45854226f2599d1a10b4617dc13c49c7a55a281c4e34a7b85420a7c4f14a2d937229ec54b496192c20a3451649c7905e09da4bac97516660a8c15089c69667280414f8bd2960f4b449788e811af92a3e4fa8a8f156d2b5e956882e951f0a7c5e14a7f85460a9454c4a7d86c2033404c81c4944f2d1c4f141358e6204d24ccc99905120a1c4de4999968a0a7c4cc47e58bee1f924cfc25b259120262ce880885170a2c513899e94f70a8c5d94995853e0a1c4ca4a2785120a1c4e2499f933e0a7c5a649fd806a0e0a4f5c13713d31cb4321483994f62bbc14f897e9063187c02d40558b4e039402a40b184a602c23f2c0f3048a024c13d448d818e1f9495c848c8bab17dc12e85d4873f0f0c1cf81dc8ec3173c3b04809847a2142403d25112f91fee2fe851b07cd1fb620993d28fd7146c962451d8a3a05fc2ad47e983e209ea3f0c67f26bd1eb633992d28f0f49c48a8478189f24c323bec4a718e11dee15890288ef315ac93442c38cba0b0a289c3cd0d7e055462d8513101206643f0840c8ee7054418f47618e4a114c56b457b8a660f34289c57b24fa144a39bc6f306411bde2278a7e879f169c1e183ce8d932d945e646518bea0f9a325d08f21160ee484346458bb6168a309c3f907e638fa2dac70909dd16360578f431e920fac7a340af815e41741f7905a815f0fe45a44055877e0fe402a80ae8b03165c2ef452d8cfe0bda294d31d03d9144607080ac816300c40b680b089672b645778305163505ae1ae8361096605ac6818d751cfa093c261cac3066e2b02119ca8f18f505ae259825904c635d473e816b1b26372c6df8e1f05ae34620b5ccdb066a020c1ae81af036e0d7c1b0831d04662ccc3bd82e10ee636cc0b5917f1a32062c0b68a2682d7020c1128227193205ac70c44b39bba09846ee835d035e06dc98383531a9e01ea06fd2c701bd121e0ed80850e6d12162b5856d0085037e73d8e170ace15b472f80df1ca5120e94a883881bf15b472f80df07660f0425f8e331ab232c211ace350469108e2c6877904690e9672680d527a50ab60ae81d50a9a063a155c5390a21059640387fa827f0d84313871c826b479432140f783964852021c5b90751001602184f9000a27a2071c54b2289011e0b28134808700142b2855f17c6301a002c0430db20012021c0050abe038c07b813f055a010c24184c5090d010e00282ad01ee038c2b0855f0846001415684c5000a010c15680f701c6157c60780470c3a130a023c64f0caa15742af93b322be4ccc6328c67172a0c743728c6a808704fc21884850086188402383dd0b461a141d282aa80870de41bb83750085121615680f701c6120e00285610abe108e2628c40855b03dc156856101c6157c62084f5027d0ab609f8431055a12cc2728526855b04fc15681b508460e9438484e70a510ab609f800508620aac156865103110ab62ae8005027e0ab421882ab03110ab63298529036606dc3f493b2827f03dc07180050ac215742b1855f0862312c4a28c3b027e19ac3628621254a0f742d182ad085a17043d68bf10e3a0efc98d8c6c855b157c2b180f701c630ec0028561189604fc36281b516d504fe07180f70abe158c61d85610a9e312a07bc00501ee13142b180e309f220c460540f7886248ea071c43101c648ec370800481c703dc071868d000a10c415686e10ac2157c2b18c4b0d8a251424c855d027e0f7460b848314de150c6fb92fb25ca0cfc5cc44838d8a05745598653268a168c310818f035a06bc9a4842c855b1b8c002413fa38e194c25940e381ee126400285610aba158c2af82ad18962514325848314de043c07186c527b619a43728485238e4d141ee8c61027d121636293db0cd21b948a291c7036e0f7409fc1950e39038e156856301ee157c2418a6f021e192c2b08c4b093200142ae848518d634549a285811ffa14b407e813f220227e464a80e319ad16062b0855f0ac6312c5bd91251b1e0ac45cc81670da20cba296c67f1ffa04ac32a939f02ce12248af8423038912161a28bc6890703dc156855f0ac600142b08c4b03a605745598553268a1096371818e855b03dc2b182ad0a06306c2a58be887bf16e498642ad81ee15842b18c4f17de158407b8563086200143559175189a112460a40f78abe158407b84f917ee03dc27c85610abe27f207bc0f7055a0e9427382ad01ee0e943848005036a1b8429443a5838206ec2ae84310e3a0e941ba83a3007d0e96277851f084d0ab638880f70376109427780050ca60de431040f788620aac002812d01ee10a421687e9033f194c0c440f7800a03dc21884e509d6067c20f86e10965067e36280050aba1c7437081b70a5103de21880f7227a13e430e85610abe1fb207bc37701ee10c40cf84e50c4210b2155c625074610b20cfc0f7086204b43f4842d0746062207bc0f7000a067c32986550ac215742af84f9025a))) (q (q (ReplayFast.packedGroup 6 0x3bfc1da8f1486b70e5423c9176860f234418385a10b3e166c1ad937d0c120c1c44082a512a10d6e183829911010c1e27a835b10f223441838c73051a236a183c30709ea0d6c27f8443123631e443c917911a20a7c4568311103a210c1b9837507fe332c331830b0d32119c51443ff89ea0d6c27f844311a2153c4a188950a6a4412183c35b09fe110c27a891b18f223bc26e87ad0cea246c43c8307115a243c4a3872d10620ffa3d6c8d118e6236c146887889bb1724468830514110c1e2e88307179d110e1ad84f512890d6e221835b09fe16842cf859b09ba182446344dd89fe0d6c43e847785322342221c443088f13fc237444389fe0d6c4a6887d0886007c1b9801906ea0ddc48f89250b9e1af486b8081072624dc639805b084d110e27f8443129a115c48f4443922a24b21adc44306b61154223887286b71c8426e835b049a153c0118019017a11dc42c87ad0232332c371819290b30a0c42c8863853203da42cc8d5192a23723d6c44309ba1eb41ad4477888613741ad854f0a5e156423b87ad8f5a03dc141888488ef02848828349050603dc23b88dc89bb153c43d84dd1932217a26ec44302d21eb4468435b86b62444431435b888613fc2a7835b098a131c42c860909b921661b98375124a11bc35e82dd23fe052c16a8a2889bb231445e894f117e31cc62688b286b71c8422184ff0a9e008c2cf80191222231445e860b129e14cc45f8c7318d222cc06281b506b602f41ba8379243a220c05188af10b23e0c26e8f6c9223110c27f837306ea1824492846f0d7a052c63b8a288887336c48b887122f220643ed854f123a2d6c07b8443053e2292221c87118e603dc22189191242031c4884cdb90e2113c48b4cab8876114c49c47ad8e42459440e88430616470c65587ad0cc6332c44186091139332e1b98379023232c62ac84d6995707441858d428af31c842bc454f8a9e1f5264cc535220a234264ac34925b11a662e48c770d3131e622a887898ef0c2c4684c4d851a2342504c1d11ac20b6c33a88ee929f0dd41bb8403079a0e4c23390d0922b10c4482857691170dd41bc86730cea222a475c37506f223ac96b893290df0dd41bc886e919b0dd41bc88cd25ae236a3ecc37506f219cc33a87d891e3250c96b88f092270a9446848378882183c41b490f854a0a444874911879a488a487c0f711b505de14881770862113c482892e921b06e438e42f58cfe0bd2485cb5b10e124261b188d0919722b41c988a6918718f430548bb8c22183c46a8c731245110e221856f0f8731cc2334443839e1ca4221857d103a210c3e188c30c12110c011837300320dd40708299117602f47af83b71ed5230e48286090502187c9318b470b92230c14c88be91870a6446588bb23fa468c46144438862110c22789051245241e29992f291a303dc468911481f70ddc1bc80fa91a303dc30488d0920b0dd41bb8c6091f30dd41bb861d08c6109a47bc54b0fa923ce1a4918e91cb157c2b1856518ae24da457c37706f2054c0a888c5091222da451c8a3091222ba45cc37706f223e4244891c911723cc96b8944910f31cc947486f90d24b5c43c481f903e253c3928950903f1c7c390894c8fb3221c96b88948fab0ddc1bc934e8aef113c21c893681ef03dc30f891281ef03dc488886f18e624244838439122615dc63c89050faa222c63b890f079a22e440f87d891731f544458023003202f41a884ff18b91f661b9837506ee3da47ae863d076a3dda3eac905120e21bc0118373003205a405180bb23de13fc485457781ee2444639890910de241c011837300320ddc2ab854b0aaa222c05d890f1216241405183cd06fa3d721ffc4670c8503de1bc837707fe243c24488f706ae15a4504852f10de073c6398909120e10e448980c70aca0d843968ab30d8a222c38e81510aee245439080f70fb115de9ec867d11ca2434092857687ff2824297886f039e31cc48489070872244c06383cd0faa0ffc40fc0a50fb3182445c47d58faa1f643ed881f270a1032504c56f18e62424233886f120e10e4011801906ee4b844878c4d111602ec9254913922621bc14e88b918e624243078445120e3254488846b0e4a2824639890906f22acc600890f11ee14cc2894a098e4a21bc0e789070c1e1114063802306e6006444580bb0a82028c3ac8a091ebe0edc4824c9590de2424489844508d231e6483886f004600641bb92290122222c05d890f014649d263bc54d189931ce3148c7298eb0e4c3ff923698e70dd41bb80d5085d31b62528fcc98d7420c1e18ede98d30dd41bb861d085d319e1be892c98cb22f414c887298c318742134c5d97ea2fbc62e84f911293176446873500460dcc00c837506ee075c2c48463111e02ec448837d07263d6c85783f5215130d627c892897df2fbc61a4c5789f224ca627c37706f2246448e8537079a43a423984f9123531360ae92ae986b4a340ea911b235630d261bc3bd215d30d6011859f0c6e1824124827918530a04468c86f11720a0c46842819852218c140886498530a649e24bf5921621dc5fa829911812fd63048bf498072364148894097eb0a944a04bef8046006430480bc97d314cc493493b81aa44fa476c8ed25ae24ea1c7c38f1afe06321d2c3a504f12f9e509829f12a52f8e0e9932c96932d245584bd3905241ba5e6d2ad109e) (ReplayFast.packedGroup 6 0x5de0bb922906f20ddc07a82311206122427c8357129614dc490857f063505de118837906ee03d4481848912960c1c1ba8177129a15dc49c83cd09f241c44a390d3072624822bbc23102ee25341bc837701ea240c2448357060e2274011837300320ddc1bc80bb10fe028c2bb85cb20e23d847b983eb0afe3dea2e5c37506ee0de42bf80388aef0dcc8f7892082ef08c41bc837701ea240c244894b113a054c1ab853708f20c1c0118373003215bc3908eab0ab620643ed857711c24f0449c80bb10fe14cc0518f63094605da2bbd10501ed110e1b983790885153e8398f4a8a670dcc1bb837921d243141f98f8289bb4b5c282430f860e16843374231861e0de4338830706ea08c45aa447788f20cd46a9430f84620c3c226847902f60d5a187c8d1054a21f2135c53d0a6e2522118c8d1051e0a9447b8357060e16841b9837706f221ec4328c7310ea0f3421b8469216a438433784a121cd03ee18385048183008c00c8609018103d607a8379156623dc23c830701f6226c447889310be113c3ec817b98ee2b2207dc0f50faa14bc47b847902f603ec496872103963aac40d8763275903ee07a80fb036a23dc1ba8377046210c4214857710fa10d443a423181ea00641bc8ab3060e0094468811d02f6008c07a801906f22acc05d88f708f20c1c2d0866f0616415c9ca887c82f703d407d814f11ee11e4183893f124e21dc390833f0ded03d607a823104d605ec1878477060e249c29c837506f2245c27c892908e60e4c2bf90da88ef0c3c201817b04d603d41ffc873111e155c2348bef06a211dc45e430f82f603d4155c92318e623e446a892f052221ca0bdc26b046203d4187817b08d231cc29d83070afe0aac1ff8c0310ed0ffe27c831a85572484469829110e105ee187823104d603d4011801902d202ec47c830706e60de4468833b02f613e41558875123224cc051837d08e63d82155c53b079a316c406876702f204342bf82aa82f714ec0aa893102f621da187c231060e0c3c29b8bf4861f0d5c18788d086af0c1c5fa430f846203d4187855709f20c6c6278c7311a60a34438431b88f20c1c1b9837906fa0ffc8628473126623e483889250b9e432a187c26b046203d41b9837909f22254239857f218a0df444642ab86e60ddc1bc90b921d2128c7ed426b81ea1cbc91d80f5245208c423c852f0a661374155892f111e0c3c46a88d1067609ac61a430f81ee182463242ab8a6614bc07a82310d7e15841ab8479060e0dd41bb83790a9e31cc07b8723055624e427c83cd18b6251c838879f0ce6434c870840710550aae2a780f706c2137429780f5245208c42b3861f0c121b9c3708bc70556217c14c888285570c6c011859f049211e407b85a10b36072419d84f905561a2c3d28b7d05fa0c3c94c889f053221822a7c5330a5e03d491482310a9e238444288f911ae316c406876711a2172c30488b28a9f14cc29780f5245208c41ab84790a9e22743ec88f91122185c34c88528a9f137429780f5046211e4468833b222a23e427c826b12664bcc219891a84d71c8c0aa86bf0ac20d5c3398845101a1e7c3ce882b04d60c8a26ec5330a5e03d491482310d7e15841ab8479060e2504493889309ba23e44988c5b101a1e7c3b3854f11b2185c41586998e4623422a7c0f70c12172c46045338a5e08c423c830706ea0ddc38f853309ba153c306860f084e24c226ec479060e0dd41bc84dc8a9f249c1ab8853126231cc46c829110ed14ce23c871f0a5e03d491482310d7e15841ab837506ee0de4299888f0fb2153c41588530f3e224442280391129153e1ba83770c1a183c21388908a6714cc46844439ebe110c7bd453388f218b4297823102aa1afc0e4833b0dce1b84155879b0f4a0c8c5be822f054a0a8488a82fd060a218494c886885570cec35f837306f21d943cf81790556043425290a4846308c44a5869911a108c6183893d0636008c2cf837300321824462824910f602f448e892b014a0df479b82310a9d03d607a85330f5a182446247ad90f60a0c2a7c86311b914ce07a853311a20c1c3178f91103220143d68c5b0a9e31cc42bc60905011eb6183862f08f20dd41bc892710ae24a496b88e9060a370c3048339117918be2988be88a9f11e4183893110ae23ac18286091b860ce445f453381ea23442d0859f0b361824463829910f9144e239924689bb19cc33a88ec81eb207c1ab8479060e0dd41bc84dd124e24b449788bb125621cc42b855f0a621afc8c680f51251137623c830706ea0ddc1bc851309ba14cc4a0894d1296215c4a3846f007114ce28984dd18e61eb429988df052221f2299c6bf0ac231cc40f835708f20dd41bb8533089a15d4410854f1056183423784268a9f19cc33a88cd052221ba289c81f0a9e03dc317860f0a261eb646e829110f5153e40f854f0a26252c34cc2a510f518be4a6894b11c210d4483457b86ea0de4339867511e103d696b881901ea23a2289c57b0a6610d4289457b86ae11e4183888b23b624fa2a7c6f50c1e25344a581d1086a05542bd44dd903e0d5c23c8307126224dc49c89351246157c42b844d0a621afc47585750cea2074410882b1086184446b80f70c5e47f223cc8d111020a944a8859f0b42166c23c860926f911e6141886311c5110e2508f8087ff0dcc1bb8537079a0df485c43959dea)) (q (ReplayFast.packedGroup 6 0x140418b82810bba008c07b8a29060210c401280c106ea0dcc00c89450726319c82c4025803216841188025057e030489891c3277e0cdc77d88b6850300e4281801f00320304464894d10fe11548e140f780320c1c060803906e60dd42ee8a290862008c45f91c3126d008e6398c28803f008c07b837506e6006401c83070bba1af4118801f0b36140c18b87c3276103de00c8231007223d443f84fb0a06251c4a68c7506ae4452011c01900720ddc1bc814b09f6140c30482ab129a12241408337120500664858039060e24840608025003e008c00c80f727aa10c41e492cb23860d921e4c60912410d9e7a683b51e890d96281891e84d7030401c837306ea1af435b8ed704d63b621abcc7312710cce060837306ea41641e0906686373b641da8ee0861f0edc1e1906c84d70ecc76d4231846209ac183c01903cd0c06060893f12622b34460426b807223449ad8856846324841188039062a0dd41bc92d704d60aae060803906e60dd41bc85010286250483886c920d2417c35583b520fd09ae01c8ffd0b4200941bb837904d50a06060837506ee373c6e18431195614bc293423180723ff418a837506f24b5c2d0802506ee1404490823120e209ae24482c0846303041b9837506f241a482f83b71db9067633b8512830b140c237417b8a7e4eb2060c8d1030a05ec060826b18e623941b3836505fa00e4484837706f20a7c45384fb0a06140421f80c7119622b445888ab0ffe31d42be88a1103219fc3ed840f0df21bd427184df033a11cc3a288a2830b00e40bd80c104d631cc1b3836510c221d427d8503042a084c43c887d0726221c1e440c18182140c01c40c184d631cc1b3836502f600e4060910d030a244c49c84fb26b608c20c2cc7302f6443401c887510fa21fc27d935b230e21e40c28868818309ac63980c1007109ae1408609220d08c647a894d24f2251a0c2d281246d05ee0bd803910e2140c4898b5b124231cc060417b8072229418480f723f21f8418088e682ef1cc42ee86b881f71c2c37440f587864082060c61f08ce498a01cc0c1007203d423c830706ea0ddc1bc818511f6249c4968177122e223c24481530c5e15e40e5855b103603ec3b192d7025a23a427786750e0223cc0bd4185807203d447d8efb01820c1c2d0802506ea0de4118417b82ee054c01c80f511f61b1c060892d060e249c23c88bd08ee1ba4331860923c2173c49740fb81f6030627c803906ea0de40bd89290182061449189170726435421f8872830b05ec01c80c111f224bc439891708f20de42e78457124a43ba0bdc039055605ec060c039060e0304493417b8072245c01c817b072624a20bdc40300720c1c1ba83790afe436c49381770a720ffa0bbc03901ea0ddc1bc88fb091224aa060d117007203d41bb8379091223ea01cc03902ee10c44828ad302f605dc1ab837706f2061413583f901823dcc37084a11ef10306060817a84d70ddc1b9818506f242dc0bb8431245205ec1ab8307004a006437090bb094a04747e3418582ee10c447b817b007224141ab837306ea0de41f583ef01823d6c7b08405126a11cc62b417b82f605dc218802306e600641bb919b030a48a405d8f7507d63d8a0c2c177007210c44828ad282f70d5c297853d0a6e09ac3ea894882ef0d5c187817b02ee0d5c23c83070b420dcc1bb866f030a199485d4185807218241ab81770b420c1c3378333030a0df418d4185849a0ddc1bc840121d612b47ec81851ee61b9c1299098880309341bb84a109463f740c28f790dce094c84d433386e60ddc1bc90b921d21284876431b804a007c0118019259506160c2939a861f05dc1ab83070b4209ac18d866f061d0c6e1b9837706f20c6c2bf90b9094243a218dc37306ee0de485a84a121c10c3e1bb90e70afe43b20bbc17711ee03d401c817711f20c6c1ab830f0aae030420086090dc20f3444c8333118903062ab80c10071100601c88f90aae22441ab86090dc222fc199c0a70afe110a18dc8ff079a23f2187c03904d60d5c183802500460dcc00c8333017614cc18786e3023a0c6c2508c6c861f00e43638735061e1ba2199c34f17dd09ae01c835701ea0c1c29785370a8631743ea88ff069e22620bbc35702ee05ee29787d504d505de1ab80f506ee0de40bb8507091224040bd837d117105ee1bc80f5156611e4390857510361f5c0bd8609007105ee1bc83770912222445b80a7080105de0bd8176863743341f98f8882f700e463481b506ea31cc18385a1004a008c2cf837902f61b1c3048247066608c626e82be82f731cc07a886b189a233a0bbc03906ae03d423c83070b4205dc390857510361f5c0bd88fd0462156c337831a886b19d4182869686370d3c3048665117e0dcc18d840104a6424218dc37d123108c607a88fd00720d5c23c83070b4200941b9801906f21b1c396866f0dd219941a7811d21f105ee23c8357079a15ec0bd417792920f3449b403986ae03d4183837706f208c44818489129605dc4a6831b20e211bc1b9837506ee0de401c8939086a0f342bb90b4863708c40bb894d103e0d5c1bc837701ea240c244894b0a6e11e4332831b086215d440e87f7095e15de1be8920863711e41ab823101ea240c1bc83770912252c29b866506e60c6c86286e121910c6e23c83570cca0c1c2d0866f06ee0de487583eb21e1) (q (ReplayFast.packedGroup 6 0x159c3898b7d184a0a4c557831702ed03660f182db03320a6c025822b073a1c5c0e185670ad221e42858a59147a140430b80d91456172c13d8a2f03d60c1496e8791104220049248407246908ae02582db073a14bc298856d045606c40dc8119031e0cd48e883110ad60d3c21d838f1b9e2eb45d48b9b16c22e1491b92070c3110ee9da91d085b7012c1ce852f095e14c416d81e2873f0144078419983c60e740cc850d0a62012c29782da871f1c5c382935085b708ac0d881b9071e47a4103868d0bba0c5c25f8db7192201341cf422b8e2e1c142b3856d0455066628685310096066438b87050ace15b416d822b88c2119c6e4822b0c850b6e29781b1037204640c783350ace15b48e8850106220b6c2308dce85b70cd41ce856b0ad22eb45d78bb516c20d3c390867324862e120ccc50d0a5e06c40dc8119031e0cd4298839d0ad615b43ee85011b9e2eb45d48a9717362ed42e887210ce60b6c0cc843a8fbb159c2b68abf073a159c2b68b0105262aa229ac01b010114c617e804b073a1c4c29a87fd0a622eac18582ff0612304c5b687dd15551ff617e87130ad22ebc18582ff061230845b78aad0fbb05dc3f085dd03d6003a25cc5691bd6378425c8df28a6b14bc0dc91912439143614d839d095e140452f850d061628f2286c29b073a285c51e8343073a21e48988a448537012c1ce856902d214d428684af175e0a6c2808c20853719cc2b48b150e2e1c1418584df238617249a8404b873a15a4025816910f212bc442844110ea14d460f860f039615a42808c21230e207440c87fd0fb61f745ec404b9106012c1ce88850232221c2988b1118220a6c5d54887873a15a4606839d0ad214c460f8b1505362eba442c56718462ec42b3829b162d220e1ce8a1711062972025c39d0a5e06c40dc8d4f031a012c50b8a5d073a220e14d8a3c809714bc0dc81b11a9e06344418569073a21e4220804b0ace15b40b7846519d5220e29781b90362353c0c6804b073a159c2b4856d183a296c0b8816f19b24db43718ce71a0214246789377059e3332025c52f037206c46a7818d10f20e742b385690ada012c6a78cbd073a159c58b860b0bee4e9a025c04b0883110452e8535183d12be1ce8569095e2206440853f15cd220652c853114a921fe2ce860a90f705c498f4879873a159c2b4856d180a301c29a8a5290ef0e742b38569183a296c28481711be50a3e1478ad0873b4dbc43c85670ada21dc1f683f1073a4dbc43b88790ace15b423283f507da21ea43cc8790e2e1c1473d864290fb014402980f090f321f42b6856910f20f8443f920d1c160fdc31e8e4290ff339c31e83fb1c8521f61f883f507da159c2b6887d08ce383a43ec5670ada48342338cea90f339ec43c83ed07ea0fc4707887ba41a33aa43cc5f510ef39ec72183fb19ce0fdc9068e0a8a6f004c6f144af8ace15a42578a6914b614dc53844af8ace15a451b84af181d21d6286850a8faf19ec33c87d690e70d742b3872f0d8e2142438c677248d21be96187e1224911fe07784a308fd21ae22a8dce90d3075c9134865875e1af23b0c3030ec120ce0df81c300d5019e033883290c720140c6409b81361804123486183a647540c5485f83d647142dd800e8887034c01342eb8aa2110a047c08f05d5216e113917e890303bc24048598e221c0c35c485786a2064a429c5bb0446178a428c5bd269105962d9805704d20e8489d8f16826b05940ce4019803204d2422c019166520ae00c92b09013006440446458032191240fc01926f100fe00c803e808f0064023480d80322a72402c01924e51ffe00c92928fef00649ba47e980324e1a3efc01915791f6600c923c8faf00649eb4621803218823eac019193d1f0e00c929e8f5b006442d479f8032491208ac01902291e7600c91a08efb0064900477b803247923b3c01910a11d6600c91888e8b00648be41958032065239bc01922dd04be00c812e8d3f006489640278032009a2d1c0190b451a562e7869487931e8c3d0878f0f2a0f2234cc1b7121905ee0e5817a8d130d3492d43d387e60f4a317c0d12651172e30f87e882c316a43be407982c201e22d0c0051a51167e0028e0c8b370014653457b800a398a2bcc0051cb915de0028dc68aeb0014674453d800a3902299c0051cb1149e0028e688a2700147144507803247ea21dc43b0fbd137e18589c289bb0ef491f44cf849e32e211bc653046d046e1ac811a895f150c7b744898e4647f223cc463245111de19b82ff0ef50bd618982f488e700146f7444382ba074c95f440187e600cc6a0416582ca21121ffc6c50dd10f2639b82e486f31c8405943778c52281a1bac4e5243d0dce34f86a90e390d96267913286af18dc31f93b286671a2442a4307869e063a180c459089a25fa155c67b0b8d0a2e01a80ef1cca0e12140c0190d961b3c80f426b9eaa427c0b78fbc8463072c2a0844f01461d6207bc28b12d503065478a7f168a25c201cca2d14f62d22012c0251dca0ef48474025876e0ed477640238b520e1200cc039004a008c281801908a608c2011c023004a03dc13580c106e60dd40a58691145108c622b887c81ef030401c837306ea01b435e86b706660edc82e40258032244c43840238072140c00c862d08da31cc88a401f877a416200cc8d100320c1c060803906e60dd400f84fb0a06) (ReplayFast.packedGroup 6 0x13401880771ae6076c04281550eda1d0443e818682ab15a42b685ef02a901de2b4856b01da0b6c09a937101e2104416b80771bc209649cb40778ad215ac07682db026a4dc4078841105ae4e3c6f580311be612fc2d2820f00ee061e9cc8c9680ef15a42b580ed05b604d49b880f1097e0f0c43e87b50e9e15a42b580ed05b604d49b880f1097e085c03b413581b2364416b8d0c81e303b411381e700260e3c02081e30d220b6c8c9839d01e20b5c6f98c971bc233646f382930c8e12942d48053070a1eac3db87ef08fe12041b885690ada4db412c8deb1ae617bc04483f31d52076c1ad40f181da089c0f38013071e01040f1824d0d220b6c8c9839d0ad215b46418d1d197a34842d483b726da09646928d0901120fcc09a40ed81b203b438681bf03721c4c6c580f11bb60f5c6d882d71a22104493582f9256a4e74198413381c225da078c0ed01b2362c32a8713037e0ec400781eb05f20afc00b82bd03d2070c38681b914e5036607882cb01da0b3409981870822344402580df09a60362099cd3f026610220c3c04b01be104435684c523d103c607680f1059e061c6d88e010096037c26289dc830f03c40c380ed059e376c0e1c04b0dca037a0c3d39901e2012c06f86e5030e12fc1678cb719a6081c10d8d69232a34040e193931c45070e07080510b4e0f0c6998d4907e616520c3c22719a504d6070848281e303b407893071a22104438b81c30d22089c9da93bb1906465410082791a1232f4134820b01c2259a099c85b1bb503c668b80ed028a36c2076c1b105fa03b434881bf029a0bf407880ed0d22012c06f870d037e15ac0dc87130ad249ac26986e505f221bc1978133058a0d8c6468187199a03844de89a3135e270409a89be830f012c06f84d30ace15a43a64133a4d6012c06f84d310de070c38b827b05fa1c4c0df82f90dca45fc34885670ad235346c882e10e9a325c66c898d01c217744d640f181da1a4417e8717038606fc38980f103d60be4120839f22fe09ec20382c905a608fc8ca8187199a04cc64641878096061c06f413385fa159c389856d01c226b40bb8133090a44d488689fb045638aa11fc2fd008a1c4c0df82f90d221c340dc823f1b21101e17e80ed073e01141208713037e03c40f582f90d221c340dc82611c020b146d6823f81fa4ad4198823f004e1214419439f85fa06fc076869103620532120c2fd037e03b434881b124a903c607680f103c6497410f8d6905aa3412078c0ed0096037c07882d505920b4c100926b1a8e061c6a642018e2e070c6828d17043e16ec12a81e704f2004c10040f181da1c5c0e18d6924d6087c2dd8d3f03ce0b440098e0109b60802076c4bf08220b541688241001e03b42b980f11c0209849cb8e23076a164c3da874f23ee0e7c65b424188220b5412082d11c02098417e840925064742120c411058e0b440f582fd0096037c262840704821b946c842418096037c38981bf05f21c5c38681b90caa0afc15e86e5002e0cc40f481e704821d1411688970555101e02580df0dca19bc32a8d908763012c1d880de87af012c37380de8763131406c439f843200b403b83d7073d0e761ce8035005e320a1cecd1d005a32721c7c56b0ada16e41d843238b76178a16dc85b08110a6e9c883e88527325c1db8de6845708ac70783b7195108ae1d983bb193906662808318832f169c01a83868267159c2b685dd08d9036635591e88097012c38681970e0a14bc30485690ada4db437480d9073a159c0cc813310f2110426684b508ca34ac6f88e4310f6396a0ccc4af026714bc0d881b9032e353c0c840d9873a159c5d8804b0e2e070c06c860904b6308c13c87ae81b3159c1ce8bb102662e4419b80d90ad230742b68df30a1205569b68dea8267159c1ce813316a62ec414689e08267012c0dc859081b3159c1ce8bb10ace0e749bb8133172215ac60b835501b20cdc0cc8c250ce61c8c0aa87a105260da20aac5670ad230740aa86bf0ada301c0e1855d0f2a209c191860f0c2e08bc611919d16a50666297870d0e0a15ac2b481970dd2202c97f419784c2012a099c04b0e1a06e41a6832e81b30e740df85670e260bf417b82ff16e1012e2b3839d01b22c5c025852f036206e42b4856d26da04cc0cb81991df62e4419e822b0ca61b8c335818f1afe12e2115c567053608ac5b8429b8e361c340df87050e260bec42f877c8457159c58b8b91067a0ac43718d908333065c0998567073a036458b804b0e361c340df870503721c4c2578a5b0cd61b8c3be83491b220cbc42f8b9105f62ee20cbd25d0ad215ac9b88197026615a42b6936d0ace0e7406c8b1714b61b8c1a48d1710ee37aa0cbc1330a5e06c40dc84248267159c1ce80d9009604cc5d882fd0ace1c4c184830b155e05dc61241338ace0e7406c8569183a1c34382852f0dd20a6c19a8b170096070c115819702660d3c5d88b9103321afc3d0879524560c8c5a9822f233904ce1ce856701b215ac60b822b024a2dc438687050a5e1ba4025860303c6070c0df87130b960c44622813303f20d4c17b91190b4508ae2b3839d01b215a460e870d0e0a14bc374822b0537054c0aa8a5b069e2e42115c0d90ace0e745d880d90ace0e7438687050a5e1ba419a804b04560a4e0e689e084570d542b3856d180e2c5c2ae81990f4a069c06389e08333)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f92142c24d03d20054142821f0e8211968ae91470bee03cc0da84648e830a1412681e9043e1d042dfc03b24ba0f442df465d8c7e1972142c2850c3e1d0412681e9007608b40fa801524ba1cb43be874d0ea30f448ce474d81e619768ea8058850b1d0412681e9007608b40fa82531a9e4e5c71c865d050a189c1b1834912b11d06126821b06c207a400b87410a17187c8ae91470fca06d4396850b02a91d0612681e90026089410d822704a6093c6a78e390e824ab44278f3904e616fa3a0c24d04364cfc13b458f8d661c5c2c783c104a23d5239eced5209e0edc82844b9897214c238ece8f1e860edc7a2471b99aa09446b8434194860d045c347179ea2094480947139eae094480c470d9ea6094480a470582d6324c1e18df88d8735c46998df88c97192c80b90a1076a424a07acec70d8603d476446c3876a0edc76546ad8fd21ae22b5c0a7014a256a0a0c139028201da012c0250ad6421a313cf131e99143e2e387368507093c1298f2d1e763a341418f368a17142c8dd429d8d5a3d52142c29905390a0e2878285050504de31381368d673b141288e908d5b03940708ee88cbb0934323c64710fe2112323c1b5035a49740c5429d853a455230dc61b049e094c79a42f183d6020c09a82f10526168a30dcf4104a2404230bc9c905322e6a2e9c01d101917469d282768b9706d40d6818e826f1c4438181370be21d1435c45bfa74a09ea2cac05f27a62f322b9c4f5243d15b631e88528a1f0a0c14e850e8ad742541e18ee68903074c3e843578e5a0d5c36984808ad30f0c7484567a1263ba41db908a8abb177c298c7e901bd148e2fb824d0c15143636c81b88a170bb420440198b3200644f544ed89da0eaa141c0510b62085c01785a70505142600b840885071dc42e982831b5112fe02885b1191d119631a8464897317cc05544af9d0a177a252c0ef040902f60e180bc89271cc436387e9011e0364242c61b0fed120607785a288ff051c09d807688cb176431d80590b4511864028076888303f4013443b934a275c18289b6884b00fc29244118e1e14aa143c993136e0a1c4b64409826a0afa203c5230d3110060a980c7071d0f5e28185e685030d74140808e82c7058c0af802687a306b492043b186264a621d2d36315d10e7e1b0812d03a607143e8814d00fe20121cec24302c6493c13c438f8aca0d6460c4385a3c642ac24943738b7e0e94726437185fe1ea21b2c36506e23fa42538fca86e3126c24e8fd086cb20d47f64067812e01da007c00f00cd0d6e007885086af003c1ab432f801e0dca16dc00f24590b0e0078a7c81af003c06b4293801e2d32145c00f179109960078a8a8483003c5e3423f801e450209ec00f027908ae00782c2827f003c09f420f801e212a100c00f04c907be0078ada838b003c3ef41c3801e265a0dfc00f279906e600793b28363003c9a64065801e019207cc00f01f1061e0078a6082ab003c6424135801e1972081c00f02050166007805881e3003c36140ef801e4712076c00f0d65037e007875881b3003c8a640b1801e458a055c00f2285023e007871c80ef003c0e2404d86a205742a9927e8097003c9e68d62809317dc12d82450136486a016c22923ad00462cc866e801f0f5c06c804b01be004400783d126ee36b2007c01101da036402580df009236b46d18d912732323403b84bf001e00b40558d96805b084402680ed05b60364686802d03dd01de07682db01b2343401680ef06e2089c8c981e303ce365c126801300820e3c6668d9b02da014c03b82591ad901de2b4856d090e1d449b684011b3d012600880ed05b61c340dc85690ada03c4047833100921a44113919303c6079c1ce824d0026005400b8041071e0b049c68e3d0b3a34fc73a8d011b0e32dc711836d00a60fa4077816d090e395c3a8840080931c340dc808f066203c4008804b01be15a42b684bf082202c40c3807700924db41b28e57037e32da03bc4110062061c25f80ed05b601dc73a8d87196e388c8ee837101de076c042887d236e20fa058c70d0372023c198801100ee353c680407781da012c06f865500ed023e078801101da0b6c0d881b9011e062c0aa84bf082201340e19399001e04d410380b118fe33c40168cfb19be07be2d384a307861cf441f40b181da4e6420884bf271e012c06f81ef195a3294043822b01621d5c3da82010b4e083a115c04b01be0fcc100c0ab193907be208816d04a6038412c89528387023c11780ed0b2a34040df9399196d06fe0b68031010e39d4077837101da0b6c43e81bf043635a40ec8253268d06fe73a91931c4647742d383c3051505560768227026b09640f140f1802203b416d804b01be37cc68b8e0106e203bc32a80f10d5a440a078c0f1011e33649c78deb010e03b416d8d17002238049cc8c97005a195425f800f009a21f410881d90a521d04133877703de0b7c15f802127bd03c60088e010caa03b402580df0e1a06e41988077a71a0af400b81e70626455a008c0ed05b615ac2b4813526e203c420882d700ee33640478d7303b60042047c041011d00462b4856b01da0b6c09a937101e2104416b807719b237cc077864706e212fc2d2804d02aa1dbc0c38c97005a21f4008808922e637aa0c3d39901d901de2b4856b01da0b6c09a937101e2104416b8df301de191c1b884bf0b4a) (ReplayFast.packedGroup 6 0x4a6094862e812f096c04b40ef83d603ba0ecc1d90a51120e01784828ee300a4977405580520152108c2110ee10a56014829490973fec7fc83ef1e5d21164ca896e906b09a44b346419332190454c47d1a146422c2568fbc8c8325c41468a8c851341747d684ad20f90a1e1438289053e2cfa29ac0150a6918e632a87d085ef18e43208698825f04bc17b441187da438c7be83f3217d0fb61f684108ae3127c2b890c888cb119417f8af09017202c4198b75176a459c52f483386160c0c5b0480b984a0c2c5d847fda0c241ac1db8ede87f71c6c3fe83fb1e851ffe08280768a1314240f347fd8e3641823fac2bb02620af2212c1bf08491ade35b83188a5743e429591f506c91a060818264882310448cd86808fcf2bb41858b0c8ef31cb43be87370ef11f7e2ee87e70fbe4f223f3c72d090a190a3efc1eb01061cb430183570d591dde1da90828ebb2bb43bb875c81e703cc04747dda2262cb2101c35f0e5a080a3e8c65302151ebe04c83e28eef0d1450a476f8cea1e3c42182e3059a1a5a059c0b315a91db69b4838d145103be04180ee8ebb2bb46e78b088eaf0d6c30b4411a17e466c7b143478a6217920d9c1b7082102760d9809d025d0ce619c834714691d46198815f08120cb203cc027267601e2023c0470fcd0fb61fd83ed07ee3d7229cc751183a303c29c8a5a8ea3299c44046858d0a171a38dd07520f20fe47a545ff86ba01da25fc4fb134110165a58405078a0f0483144059dae0efc7704397842212fa044c5ef011210143fa8396848b17fc12246a3803607f2276c00f09da01da14bc06b1009080e301873704dd00a61018029052d17462e882c905aa3e822e8cfe3058e4122014c6a30052087c12682030ba209341018d788d470934101933e8a5b13ac21344018bfa0bda127c5fd2465080e3a88361005218d431d824f0e3610048ce915d037603442dd91e704060bc4351852c8e371d44014824d276a281438d44018bee1b5c1b0863b0802061c2f24751849e4c1c014824d0ea24b1c014824d04fe093c3ae863b0c7a21a431d86350bba1ffc37387568ebb00a4126827f0bb21df23acd1bf24423f223abc7790e1a14123a8c1bd035e4ed4502814c8d47175c35180de8e9b11bc966474187a209ea38dc21f24ba0f448a3470d83721c32149c2930c150a6636586cf0c8902c61ae808f01620a62389d05d0d26430a34ec72d01ea023a340c3eb1ee900a6014824d250510ee3688e6c81eb0d6c1d786810ef900a621d8029049e09346a79397260e35740f48013002a267c39686d726ba03d41ad869d0efa0ebc30e87788d6706fc8dc469d8dae1a1a30bc00f075d174e0dc866e887700a4645425181de019207ac0f504a201ea137c5fd011d094e00d826e80f701ec74a83c30d3900a601482528803187c1b087310fd2023a03dcf5b1eca0ef47494029880201ec014919d049e09341a986e7087515c625483648a570d9425690f8887706b40da9380880301ec014915d03ea46740da861f06c21cb49c581350ef90a6636585a280530934014807f03d109be00985d281e71de434285a2805301ec30f8361049e093439693070bee025c36b86e70dc6023c2fe87e9258e353c0f48013002a005c01480f3069e14ac10d81f504de21140df8779228a135c90f8149227e10ec2b88299147e2d8c5df8bb7177a2e7c0e384008ae326b4389443b88761b22295c24f00f61cb437186e70dae2d1c30f820706c2099c9569147138e119c34380c50a5613fc27c82650ae2185c14c8a3f16c62efc5db8bbd173e071c1c7461792be26f44e689a913e2279c4f781c9071f054c1c7457196b21d7438b857088772d643ae87170c2e10ec05282990d662e9a38bc3c3077a42b4859849d215d1c4e4af89cd13b6029c38e45718ae216c47c7457196b215c47c7470d837e135a000c0e100011b7e7948e8907863c8235ac4b51b711ace09b861b1ece1a4c7b2461b894612b47c24523820646e209bcf211e561284792407b849a093c9838361232a07a400b85230d6604dc94c8279036a06b403d861a8d67148c126821b0ba11a1e1ad83ac8cbb19747e78ead076e3f5232ec65d07860ed4752465d9d460ef47e2461b86a61b7c204938a8bfb1a1c34185a28b7f17f4047458f8fca09da2b3c2db02150c9e1b085f704e309c42984097864e025c079450b8dae1b7c04742858d4a1ad404742838ace0a0c77383b31dc90a0e1dd83c1210d093e1278253849a078a127c2851a9e09349cb81e90026005401d93df0506093c38d87170d66094c1db858f0a161c32129c28526b9093e6a78285049a07a400a93df0506089c30d925d049e094c1688f1a8a1718f42dc90df097312e42ef4283850a09340f4801527be00ec6a7939705061c5c359871307864d72141c285049a07a400a93df007649746a79397049e094c7468f371e763c6c1e1828304360b4430d446596be0c0c5d34285849a07a400a8285043e1194142824d03d2087c28585be850b09340f4803b0a160a1492e8751049a07a400a803b0a1608b40fa82850c3e49742fb80f30b4619749ea89ea850b142c12681e9007608b40fa8013050a4e5c71c8025075a4cfc8c2450b849a07a400b83610436142c3a045699eae15a47a8474184364ab4113824d03d200ec0098285272e38e40128b37109e0eb4236827710e6)) (q (ReplayFast.packedGroup 6 0x13e440b4089862201e40eb84ff04364ab41318259120a09d40da81bb11f646b416180630112235209bcb5901c204da1d2c2a517550a8e41791608543226415189d5054226da14ed185029224ea05bc9c917ba0a945cd408988d202dc5328b89021e0cfc1f78088816f1f4448183a51f1e02dc4608b59026e1d640708d32851f272c21b89d484e307d4138407984b2098c03c4199851e2b3a03cc9fb00f21abc0cc86e10dc619bc8cb86d30ca611bc0a28857230a443447083ed0a4a14e414e909e80f3098403c42a385460a7c5d2407983320bf403c88c7028a23541b2813716b214bc07089d3136e370c19b8345136249bc4ad4079833227ec8c2846d221a241447f81df04361d9c13a8277019a034447d86c101f601e42ad48ff920623fa031d18527a61d9c0318274920b011499280ca9207240c7d082d72091240e16582cd1fc5198640f87370cc123fe77490a1042e22620ccc1450332239e2ac8856833309840cc89fa853b240c90489b6833311bc17e9185221a23fc14e890325c61a240da879d04ea239c10d819892072b3c1528901979628ea47fc9c913a626dc82b895a91fb46144fd48fb836a06b40c540cb84ee1d9c13a87110e16141c07e80ca91f3141c13c48f7812a4cea47acef9078a433a0fece4d03fa3d3c030842e8887033c22148f380c210b2478ca3d067e2e1208cc11910ad23be19b8a3291db47ac971815f224523ae414911117b923a687a90c307863c32473c2b523d5239619b8a3481f71c0c07d422b86de08aa471cb43170219dc62a48e19c0e4db246fc3a30d092366077881e841f48a42a58acf041e173c0b588d91cc123762db824091b711444e648d9878232ca46bcb5911820f141e1875891ab2e7c5f682a513991c6e39b86e8865301dc194871a8a1f1ba4385850e8fff3a6446887ff07863fac0b68f868dbf05c40b986de91a706fc8de48d19dd642341e190a6919f43ec863849d219d233687e90cb094243da465cdbd1de6127477c48c987ea0ff4844465b8e022322196d36315d20cb4195865b21612326384871101e5231e574936321fd23163a882da909b3c7c1f98fba8c371c24388871501e50e961d28d4a858717d442682c306ed0aae99d83ec83031e7c8e040d78306060406b411f823e1cc430d84850c121fdc30182ab0d5a4d0445340b5816a2182460cb8b23e63f9c2508fce8927180c24948bf9c8e3bbc85983bd219d22a61be88448c37182431a811f0bae177430d86a101bd047e304925d023d186e1b0827e8a5722a418582ff16f1047e1e8811f045a14aa09bc61b026d22a65b183031789186e30d8f7f1ecd05fe089811702fe141c0a04807836a07043ab4339867222a451e45d9930e028c51040a193c2028452d44df900e279208fc63d023d080609682008593137c16a82c91f3d137e7e182c72069024e04981408913352c3688ae8861b075c989411f8c12353c02785d924ba0f448a38029106222d41018ae3112e25ec4c589791a8a0f448ea85c90cea122426f884912a620040e991c10902047c18689851c06260214ec29d01ca039c74848b5805222d2035c69f00d522f62fe8854861b47541e8830c816f40747fa9026816b02dc05a88338d3e47020e1c8331769019e04980668173070c05c48bb8ad6467a45cc4eb111122de1d483ab0b2e4c62403c0a114bd0c6e1fe8c6a861f46b451c8f40803f007c187831a8ad715ac40348b39166128478483b31df922ce4578f0c87b300a41ec428b89ce0a2a458c3b31d4915c6242815481a744f42b880d3075d22be1d98f02803f418c00f8ed6915b0b3c815409d83760272455c09500ed229e28686d306b61df2452ca13014625ea3d7d1ad26c61eba451c2cd05ae3e7244fc66b0b450a1e143889e914306fc247489f951225b244ec61f10550c261848a9506162a9a02cd1d900b246a244dc89b014e02944af489b94aa02844ed489992da2a541528aa489174f4c2454617a51210ba186c42d0b72185a184c309061a2e9a33cc67923b1225e8cc928a912b061c2d142f98bfa0be2245d0ab0752122c2e082f884fb18a413e488f92da113c551427d81aa09f2444c08f06b61a2a38dc36f05810fee1fd871b20b915c63108426882340fc81c83b5208d0fb61f684110ae2223a1f7cf1f07de3eea044cf991f1a3ee40448fba8fff1ffc7b181711e411ffe0b9816d1f991e1636c86d304dd15c61fe8f7086df04043ff434186de0d04717452b9942451c13f43658a560d9425585708d731b4c0778744854f1e1415346818e2a1c1c35c454fa0e6153c44483f11e8d16fe2df83e0880f101c34045ffa246195408281010bfe0af22fcc72b0d7116fe2fc85be912714542484891a1ce0fcc7c0488f9ebe0fd485a488d87663f52445c295048122268398f42910f1cac356488588264c8466148838e561ba2137c35f04dd220684f8f7d02da3f7a425c84b1e620fcc80147598eb242f424e90c290fb46148d4893a90f7165c2f1487980be437a43bcb1906022c5a43acc0f13b61164608486f835e062a434d13925f90a4e36c829290bf03bc2d1485b8bfa1f6241cc02910711d0e411874326150a063988280838b074c0e243ed88620fb2428c343142110d639184348d2b1c7c34a405580660152153c029054d0aa601482a8873b03341ce462f888a4842294d3071ab9) (ReplayFast.packedGroup 6 0x113c4a945b3852a14c2176c25b0e35015e2d9805685b7023c17682da900b087c114811e8127045c0898027100a024a495c5f70c3a03cc47d92c925f2006c34e842e91f7034449d48f3837e03cc24b4205a62e23cc10248cd97ba27242228bd49153152c9b645b586c216d4143488d802e007404046858c1201e2320c4e50d0916d6454864084a324ec21781b5035a06ec2da82508f8722343bc435986b20d545af46a3853a1a8c1f34775911a00fa39dcbe714051c5e3e187171199148e47d8217041a3ad2153ccf504d20a9c3ba433d8a82149214dc851067a0a6a274c4e90a450db657791b5162d08d61b680530e75015e1348057046907661b6826900ae0762494c6ab0cdd21ee2f3887b21ba1fa412041ff802223640ff490186b60eba477c901068a23ba337d2e90cdd249e47b858c91db1b844764925a0020eaa491cf93200e128c7ff49219f5a41742519076923f2c5c56c8a1722ce2bba19ccb1715de0ce46e1491d80d2009a3b7c33f15c914ee3b7808e857f14ec15f406583d6020c98991d500c9246e36291c692331cdc44144ef8c3613ba48bc65502092456068829c8d9b0edc7e9434986924edc50a434986860d2451d453ba78e0bea14dcae5067e284a083c1070132148414d4525965a14ec58b4249a5ca46a412486cd0a49244e30593a51d0a0e2c2fa8013258124460dd810b088515462a8819287c714841f148999132085c1068ebe830702fc0c180bc8b5f07c495645ad852a35e41b0808e881348d42d785ac85f70bec204490f80522b2a445c88b06c9243643f866e92174c8c8e48a269213157c2b185651861233e46788bc920f182428749059e1a03847c048d98db21b4c303824f117a195446c48ff81de081247ed07920ba126c83b48fb9dda082c7fb48f5811e171c01f48cf85e2093a3b8c2690ee1233646788cc909b21347db466b8cd61b4c36c88d891db181c36e86ac86af180c1ab41198ab204623d7c82f0f5d237e3978b388fbf18243ef488d8c4a237a2fdc5fb11190d1e86e834681eb1c0407a476f8e02174a284d2f50a110c0e181876e89270d7424948eb91ce05cc0b88f1c91d309ec2c781b5237522064028190867b0d24428833d146109ae135888091cf3e9482a816f1e810ce619c89fe91af2bbc8068b189197284c51182a512a514ee29d8a20918f028c4c148c5852a163c6bc4877852a09dc6bc4301860221da460c987165e0a9457c48b98dba1b5445c8240820b0afc15e810523590ffe397854b07fd22ae56b809a911b09cc97c44bb897622ac328485786224c4a180c8570602113c4c44857930e11445974297a236448414b819090530a444d7417f86c205fa30dc7010c35205e0e7932a900f12845ab47138e2643023e1c8cb1e1d0b261648af48d5f011407c468f86de0aea315d13511cd10960e08719227906ce2cc81b3084914e615289aa83fb44a449d81fc8a1f4b1c03c43ef90520fba135c68f04d510de1528a3c886707cc3e14377877e2232196c4490866112c4f6420fa55a083a194c44308590bee1ae82ba854708ec226420f85460dda03cc14b00f107ee031931680f3098403c409d876a3b3a03cc0791a5e089c03c408991ea0efc1e08f1880f310dc28184370e5e07ec03c80890d7a2cdc5ae81d709fe48ec0a284f916ae096437086d511ae201c196820e811307ec07b843704c6027419482fb01110ca610d872f0c0e1fa42bf86af0a1d022603c843703f60274012872f0436096417e805b16ba02244c684ff09f205145ab899b0cba199416588bf255623b43c58acf10821a52044c60706be17f43c28088813b10dc131809d05f7155c0a28192813b11a4209841b03f6181c315843703be0964131809d062e01e4234841303f60e4421b881709fe15a42bf84f90a7223444648a26813b086c397835f0bfa027413782fb0d82161c194481780f207ec303862b072210dc39784ff09f2205c1ae86c70ea1205e567853996ba26345ab899b0cca1a542d7923483f710dc0fd8079102e1af20fdc4370a7207ea40bc4f901a34d0c06880d5075507ee2349185255a18a406a82390a06181c18c878503f514e629c84368fa31d9c15c844c8a730d84303872f08d24ab431480d503ea1eb439b850d0dd203cc2a58816886f01e423784370d5e2cdc4608317086f098c03c846f0a721f4407b825900b620a40a28311086e215a3e8c07904b21f4236fc6df0ffd230641488c08a7301e412c87d10a720c5c07b453980f209643e8853901ed230647482d722fe3f247f083c31d4d14e603c82590fa211bc02d8829166e0bf45ae899d04c6484c0a28311131a10dc29c91eb11da456c1b284d716ad14e633a8acf0b9e1d848798539179e255a21bcb370dc21b5436e88e9086e0b5c69388c491333c54105900a8fa3461423680630d791d6627892b28d1f05c40b98f228cc31b4c36c81ee89c719d409284e30b5e0de2035c06b004d01e603c8d2f044e01e229cc16f02e63f02226c50704e910de4818fbd21460b3c8194407841a085c76143ef91d6442c228844d13a50226120850e80f327ec044807906c21cbc37086d3247611a427c80d5255a18a49a1842f01de14340c4408980f2022412d872f0dce48ec47e846885df15fc1b2408993f6022415041fb86c2075c27f872f0a0604f418c868f05de07ec20386608587))) (q (q (ReplayFast.packedGroup 6 0x467439886790161062e2eb867b0ae104f690f841b08fe04f408f40d78502074c14c80d7060e056c1a7855324de062c9c48272860f13ec0ad835d03a61cac36387568503074c0ad830684e7109c2fd842881af0a64140815b06ba074c06b847f09da0d3c0c7818b1d0e1af426740d785320d3c0dd815b06ba074c0c7818b0306035c01b83d10d8e49bc13982848533074c5bf926f18022ad2140c13f06ba1a8414a823f05020a6465044cf852a1dac91286a102a912963eb8154890f058c8d64423a45e20f21cbc8f1068a239202cc3610c0618dc49a865b01a218fc8c292ad122a23ec43e81f502ce01643be86e70cae45121b5c4a5023d035e29b80d7017d081690f92cd0409036631d80d9030e1fa42f24247950e2d7210cc21f064507ee2f391e7023d05a620b847e815b014c1db93dc815319fc2fc4071815209840b49397207a0e5c818803303f6086450281e324ba087c76981e91f463fcc00a8029052a0384038874b0eaa02b499c8087201e41143008741048d08660fd9397207a0e5c818904d25063b4c10c83c303ba1ed43a7800083f74e5c81e80a907fa1b9c82540a9815240d41cb903105a249747d140a9815205a66a78f3e823b018c59f40a981523b4c81a83972062050c27440a9849a40d41cb903104b2403c0708213010a159c0ef82a71fe6087c82685570152014c821921f22a207ea054c08500564f743a3874b0e9e1d543da80a902d205cc0b6904b1f46134481e836b107e121c24c80eb02390a9e1b1821300a2133c13482a708461e0a2b3c397206245fc274c2d11f450e5e963814b1da6159c82682171a9e3cfc01580e1005240f41e185a712da086c7f9897d09d20e5a2b3cd4f1e7e052c76980e1044e078c8c9903d00f218f482483c11729155e1e192c7207914ee0148631161513a63168078892b026423f447981e62402203c4071a7111c60258466806b00d40198f2a88ab023c197840fa50a0652205c6c5065d0f7e16482c191462bdc7da42978e561ae4443413f852e18241a8804b0c0e0b0437086d90da611bc1f783af0d0a0f342ef8e1d03de16dc09f87850d3206bc1ae80831b8a063c9d08da105c226321e6c6690c890b0614b81df009618241a883ef08de181c14b838b0d0a098c16085db1232156488e9383043e08a412c83cd20ba375483e90770196201a1e6c3cd2146422c84e82d509423ef40658b56879b0b4c1689027200a24147f1826906c6032c4c842c186a20e2c342804b0c120fbc23786070bbe4ba42dd825924de4474160810105f20af214bc609052e0974311832304ee03da14bc119079a0ebc30483510646219c1ef887b03a6045c0a1829687bf16d40b543cd86a20f1c0c9860910f50f1e0db886e875f0e24906862a8323089c40241598ac6158460a40979142159a025c3c7009613fc1c4404b875e14a41d786d7245218dc39786030dc60d440c8911302b2161c2ab80f31a9e06340da8097233a012c6588365121d0ebe0ac92290b0e155c0c991cd031e06dc1d7804101790f1e914839308d10ebe91483930c1211a21c9c1590aae0f1c0c9826302b248a42c38557078e063c0da819308f2064474283930a6e10bc27c83ae878f48a423c8191222605642ab83510dc621fc1e681b502ae0f1c27889130eb10f1e43f8389078d0f3643f8587031a406c7418759078f12541b28eb28323056491485870aae17d488f937e82b3056491485f5223e161c2ab83c726964c1c0c843c7a45205642fa911f0b0e155c1e3835104c606421e3c1592452105c23c83c706c235e21e3c1590bea447c0a041ff89d201da0acd25d04c649741a885572452161c0c8815702b2446c28181450c12046408b81430f3e11a41e3891d085e24ec07d805b03fd0f1e304922906a211a408c85570b0e06440db872f052e0e9c20c871b0e6e14ea1c9c7110e320a4c07d42e78376185a0e7c8c71621069e956846c833b00a457f40b98e5a1b4c30186350a1a2252037c56f14421cec50b819d1432037450d856f14422854497806f034e02e41e341a78ade288450a819d1432069c05cc3930171069e3e087db12a6067450c80c71266288c50a892f0816103c1e686ef0df2287c509829f140623a44a981cd0f8a211c3e387a70ade28841b48697066a198c1ff419d942a254c50b844b01ba286c2b78a211266288c50a8a1706fa1cd423184f900de254c14a864307123bc41ef8a13259a0a3450640e385ce07ac956406f80de03764a984ff142a288422a81ce80df01bc46540b989f22872037ca1b12a628540378a03142624b450e80e301721f7c51240b99436254c2b78a21142a01bc5018a1300da1cd44968a1d01c6075c14a868d01ba283c1af812b262602e418586650ba63b8a06eca1d1426049418287230ac6254c0e683550ade037451040e38ac6254c0e683550ade288417e8317062228945078723024a037633280dd25aa212440081a710e206740a7847101c6287a496c56f09f2288239dc503144915be2b7892d039f073c39d48e985fa1f7c512830b1425073e4998a231426492441287a7103a1e3c4a981cf052a0a345068931144a180c1858b7d066a24d430d85fd143a283c95592dd055e07ac474493586c21cb404781550e6e07d49de493392a60a94509493186c21f7c17e82851b9e1b1c428492f887e254a496ca21142e) (ReplayFast.packedGroup 6 0xac28843c585fe0ac416c427d823a096410c8263258e01e4167827d04ea11a449343a7812a110c1f243938b4e21b2173c71105cd0e4606791a486e702641f1436b83a2205a069c62101a503d638a80f484e30d84138428b85161aca19ec72d114d0c1e228843917c90be60c88642859f22d430489fa859b0bfc4d2428783a62202132c2592505094e27580d0848b23ac4738f4b02da3ec211ac5f703b6096430541db8bee18240c886351a060d1c06c85bb0d8e163c122411d973618245ee82a5139103ae5dd87a917f5025e0e9886280e32e8c22c8ba480c33edc1df8fc0803310ac0308d790c4a109c2dc801900c310ac07586090c4a109c1d1842b00c2140c4fd899b16ba17042e28391188a13fc4c6824716ae48d433288030ff21e4c42086190d2a10d44398b8680c3189421383a3085601842e285c1188a0e444fd899b133a2d744c6824700e22d3c092923509c6200c3fc85cf0f261e9c40c8a5725be0b343d489c480e3266c4ce8b5d131a091c20440618c4a44f406781bb036a109c1d183a70b721714212842b0b32165c18b82f9045a077c013850102862d5c08e81db00c20cbc354840b0d8e025a030c98d05fe002c08782c7056a01c403082bc83b7165c3318886823b1894213839108560e8c4cd85970b8a44f40dd82f9131a48d44018793036a16e4212859925560abc488848f0816221a075c60901ed014695685c5259900d62098cc2805f11a42378393017d002e6a78051060e002c03c80351d5e00a47e88f2b01c200bc11390251fdd00be0288307001601e40f1400b806a3abc7da8213001600bc075826504c23f0c1b18a9681d7078c017800b00a2087c1678f95052a00a4117811c805f094c0058fb5006a3abc1838fd100a234ec1f983fd1fba3fb48b485f50daa1b741328187068d002e01a8eaf1f6a084c1838fd1005e00a47f783c3067a098c12c8f2b1f3603840ed80851a660a1c0058f9507e60ff47ee8fed0fda3f5c02984dd046a0f3c26c80eb08ea12644498fe8867b3fbc01a8eaf1f6a084c01483071fa201446a78f2b01c20cf4005c3c30b4e002a19ec3f30c1617d47ee433988d211bc1c988ba860f01441c483071fc613fc1f7430787120144223428780a23f8c1e2863113a9002e6a4800b090501460288207006a3abc105821704263e547f78fb50b764d62028c05104a7353c795405184a600d4757862d01c20a1c7ca8051060e06447f782590b621dc47cd4307850e00d475780e104a609647ca8f9b22ba20d2143c0351d5e0384129828712da096496383731fa20edc7eb4287806a3abc070825303223fbc01a8eaf04c24b1c10d8fc31fa23ed41b183c3136d094e01a8eaf04a63fbc01480e1272e40947e84253832218f47f1802901ca25920ecc5a7042e4cbc89c886c806b4a0c30480350d223fbc0ec83bf060d076601d803503b208947f182530d223fbc06482871f6a01f47ca8d3b0276051c01e8fd1076a3f5c5bd841b131a01dc17081630d1e01c2129c6911fde11b427c936904a50a1e956846d09f20344129cfd7076a4b3c7e841d9806a1a447f78b991fae0ed4183408184a6020208ec277279500d69418287044a3ed4103821d1f2a09847e1836304b23e6c13482631e5602143488fef0b6200ec9638fd1023a00d47eb81d901d6113459f4287850e00ec064888d113a0a82183c03d1fa10bae01b8d5685b7104c9a542cfa67e3e6a132c24d04c6096410f82611e563e6c7ca8fc301c2021415341778bea145453192db00421b7413240dd8eea03ca061ce1d11ba177a04dd2c70c06026c0bb8609032227ac024809b0c06155436a872d0c1218dc233826f098e016406181e92506004c1b540c3a506351204dc609052a01242ac85550daa1b9c370852f1a9e180c39686090322190c1378467098e0164061835d0ea2026c49540c38c8610c416d80c30052037416788510edd0b3e7ac8f3d059e3c7a061c2fd0052030a16dc2fd05b600a463d80c381ba0ce42ec90571149012630481910e5a353c14a864309fe119c02c83070c060c4406186d70dc6497426b82eb22b601245f1843b06a50bae0a284d703d214a400b88f281870c1c39686090322353c14a864309fe0bac0a2819301850bae0c8872d0c12353c14a864309fe119c183831100b210c4175925d05fa052c014891f01ba1d743ff8541250d030e304843105fa052c0a2802901ba030c3ff875c860f182418386c10d8a1b4c0f4925d002e135c27a8496860f180c396860903220c1c44f80ef27910c1e301872d067a18dc30481910dd24c1c18393c8867b180c0bb8609032227aa0bbc7e90cda05da183c1eb01061b9c36b870d10bd0afe74b8ef107e63c12061c06f0a4a0cf4061413d866204f43659126856b290c29c895885334c8c9938a2685031c04384871108a909ce0fc836104c635e20fcc08303d6050c0a2811e83c3098c92e418b80961f7209ec32b24c20ad42d180d783f222f205cc03303c102c605c866081271cd4905406182b60d7405881450226045c0a0850708863bec395926f0926024c03087e1057d02c628180d708de119c30e80b10d4a0552058c35d02b6035c2818467016211fc067813d19c60d3c93d413d8a06035c233846f0c3a1292058c0d70a0611bc08f850301ae119c237861d03a60d740ad84fb027a0f44217818b00ca)) (q (ReplayFast.packedGroup 6 0x96421c936307ce21141f98f0682d3084c73882070885053609e814d0426085c1058e7102d205147c9416986f60434256892301ca101a0a6c13d029a3b041048e71028a3ab425684a3080e0394788414d827a08541068e71029a051474e414d895a128c20380e51d7904f6103813d042e082c8c98ffe827b081c09e820d23263ada09ec20723263bda073c0e7040e04f410691d71d1504f6073820723ae3a6a073c20723ae3cca072c6530d6901860a2939d008a0184982908a80c3417419a8061058a40e2030d17f24ba01148928061003607dc303885a80c319549cf917f24ba01140b1813c8093271c167402d843e1782004c02d1f7a012414a8009005225fc07280e71e3e3a8401b8e8319da23e41ec402d80920024014897f005a3a840a6863d1f82018457f414d8052060a016c03d1f6e00b4024800900522bfc0ce863d02d23f041da8fb90dc2002c31e84310a5e00a41b683d905fa1a4c129814d1635067601488d68307355458c404980923ef401681358afe18242374061805a0f0c6fe8fb68093060c02480610269012600482cf016e187c02441839bfa00b6963802c809300244e482cf04c6096478f827701c2060a016c02d0c12020c0168fb7001200a414a81c1033a01847de863d1f82119c1e183b51d423ee45cc805f0d3a012419e87090d821cdc3628b1111160e8c24740619f6e0f0403083b31d4206445cc8fb8833b00240ce41c1801200a457f802d0e6a3edc91d8169801218f42318fc107b205a41da8ea11f72330c9e9859710e64ef20c1c0c91d4100b60168fbd026b3edc004890b007202dc1e0806107663a841118fb9255a3562016c009005a04d4237846900720a6449d92ad03ea1e0209acea1026a3eda0b4c3c3076e3f047dc85b9008613dc1254135801211a414c9185016e0f0c11a8fc0805b3edc004802d1d4211a42098fb9076e02da016c00900720a6410e92bc80130704750803d1f6e05a40168fbf07fa0fc41fb8f1f1f763ef498a8009055a11ba016c02d03823a8401e81830d0a3e94370800b02d23f044768693026a3ef4030863117fd04d60e08ea1007a04d41198d4f109904d604181c11d4200f40c1868511da1b847e082c90c0e1b7436a81691f6e090413780f3026a22243458fb90b860ed495e82ce84674b6c20a854b08cd060e0b481c11d4200f40c182331f7a00bc8b4884c84673f04030853a830707045028ea082d3020c0e08ea1007a3edc3048603052a08cc7df824102d216dc0c8834682d3020c30482950c061cb40e08ea1007a3edc1198fbf0482190c0c1884d0bd605a49a988a882d3020c0b484668307020c01b8183017e0bac173847084670ff41f88f1f05d63eea0fcc82d072500b604181c11d4200ec01e8229005a117c43d90dd0a6a2234426863d06524cea0e0d2c70382353c0fc4211810618f425c41f99f6e3c7c42683f907fa17d47de8fbf1186182c66292eb1f8218b47dc840303b1073e8c282ce83833edc12c82631e3e21341fc83fd1f7a3efc66292eb1f7246141db82ce837b08e43e841b78faa21620d7c89b039e01ba0ccc239065606d4211415f84720e74198815f03be009c0f9844c82d74994237414d8dc217e2041d2c71a9e4d540b58199029a172438781c10e0e06bc1af871506c206dc2d6898d028609840418daf1a1e0b5c11985ff08e9020e041835f06c2091c17086811b9608cc6c641b782d606643049282833305342e4808303d60d84116811f01ed05ae0a6816b06c2052c0cc8c8707860b3a0ccc08304d2066429481b702d605342d385c9010601e49cc862d0e0a084464941b7829a17240b583610a5209fc66a822519260384204419980520d741b08685098505360b5808306ba0d840a681bd03f206640db8cf707fa0fcc73b8e4f266236041348273273232cc07093e1131d09ce30486e108b106de0cc81f9013e09cc63d8d35059636920ccc447063a0acc0fc814d0a5205ac1ae81af036e0d84167842d06fa2d5c9338199056a028c19dc33f135d0c761598c7b08b50ace0fc809f04e632fc63d844709621292119c4b11a0e0b2c6b541f98a5237e40fc809f04e631ec6898d8d088e0b1c6d741f98a5237e40a6816b19aa0ff41fc8df5056637b20dec529037a120c6fc41bd89060d7438c808303d61f9429481af036e0d846c0802904d22b0c560831d067636940378dbf046505360a6849726ad05360418361005209a4563814d03f20d7413183c6829b07e429481bd035e0d846fc8447084a05320fcc36103f20a62258c08304d212c468782cb1b1112c6041835f06c20d8c1688b3505c2342a22dc4471992116c66744a5888e35ac22d8d6e829b03dc114814c892f0d8414c8425810607ac0e081910849124e03e807f004d10b60b5808303d61c640e0811f032218f45cc85350c2610b499d448386c209fc0c88d7888b7020c1af836104120b844c6819108b5111e113844688eb01e46eb445b950a2a44146896888b30d7c1b08dd10d02091a228c5a72521111e1af86b6878f0cd41e38396865f1dec1974443a3261a140f1400180024dac1f1443b81c2496221cc1e7002e4e3221ac3b704164c24056c4bd0159109e2728426885311cc6fb8cc51bd1109e25888930042116a212c845228e00e2205c96d08722a82204c6c301050f961f283c10d990f964588ea687c7) (ReplayFast.packedGroup 6 0x1a720ffc0830d0d07de041850c83df020c1ab41ed810612020e1c0830a61003e041800e837f020c1ad41b9810609020d8c08303dd068e04181be833b020c0dc4187810606c207cc08301f105a6041818681db020c07640ab810602aa047c083011d05362dc814c82ab020c0ff414d8106177c01f823e824f043c332800a824700a4562897d05222c2a078c33f0011031604182928123020c33f8315012217e41498083062a19fc04885f901e212143c2409181061f8433f85bb012217740788346812332849ad8d7880ef020c11f4039807202440ce403980ee00e410d8029012225fc57781cd010600a40488aff029a4ab414a8277105e09ec0da80c5161e048c1058ad90e5a2d1c09384670e1217dc025917b01e601bc58a838f1625049e13b81550fc9005600a8021030502463048090822b005408a4091812201dc1d780788123182404881268247064401c410381060a12048c039029a02441a686c702bd02460488b8513660a943048b928123024410589a70c120812048c2df041a040c04882ff0385040e0e381c913710246158833f02a2053413380290466040c4dc89e50cea295c5be92ed257606843d287a103d61bd435f87e30f2a4ab44ef831f13b208bc3a1840d22ba09dc218910d041e0242081c151067e08cc158814d04ce00a408187a50f420f243f1879503420c7c95b8321045e1d0c37986f5230a0b8c0f5915d04ee09d410781b502460a940fb4123983e30248bd910d0819040e1588151067e08cc95582190346048c081879b0fc608d40b4837116fa309427c8c1a82d300e4103814d04ce2ed45d692ed03d64ab45d481ed0dfa1c840b441ed8c1e1854154920303d908d615892ab0dd61bcc35f836905c62ed45d78609029a07ac9568ba90072081c1338bb30c5e17b41e587bd0ec211a40488bb082070ac4955833f02a2053418f92b7064208bc37586f306d20b8c5da8baf175a07ac8ae827704ea083c5d981b509ea45ec0818d53176108ce158814d04ce00a43c8878d0f161f8c3cb87a1063e4adc190822f0e861bac8c28369175226e431786091765086652b82e5176a1bb453c420d80ee0c5c01c420b80720c4403b420596c20a945b941f78c5e2ea20f3c1f1253208ec3ec412794ba10dc4ae410b80b2119a065c08303a6118203bc07700720534065821d04ca4572065c03900ee1f7c96380cb086200e40a68077032208b40f881f30052042c2598aff003e4f4c20d80d126a60e7c48f410b8c1201da065c039029a01dc05bc191168d01de0858469016e01dc0a1819d007205340ef91350252032c08ac0210545032e0858077028602dc23491350252053401c819d024e1e7c08a80ca82534f4c10c86bc819744d401c81df029a08b40de892923620e5c06582550505049e0ef801d025207cc0c184bf275d042e03b8143010601dc0a6819d230a08ec01c92ad03e61e7c91885af022a07d411e80d50c5235fc085846f07de4b342158205028213ec1ba880b0bd6225c47e89da8217020c95681f3230a08ec08a879f01aa075c0ef80f880ef01dc27f8127021626e45d880b708de13d40a68bad01a212349668ba88217049c0ce814d054a042c1a2833712ba30044d9410b80ee13fc09382a513c2140408589e4824f01dc27f819d029a2ecc0938345066e29746008b92824f308c5d98501184e042e1f78b8c82070e944ed4077810601dc0a6819d23aa16441e8803907121eb4081865f0caa19646ad868f0576074c0eb8d990216303c52a88751756459c5b6410b826e1b244dc82ff134d040e0ce814d00ee0f4401c87ad0b3a47542c8824f02062ecc6088b9316e60ac423b82ff1f3a0d440f34103833a053403b83d100721eb40ef91d50b22040c8c286290476095412b81830d3e49ec31c83970591040e03b83d10712067401c814d016e11a40e0810312521af49e9822c8207240c16485d104aa101410f827480ef067401c814d00fe02dc081807708d207041058021024e07dc0da859104660834114821d0216202411a890304c20b2211ac0830ca60a042d1879d0b8e19049b4423383e2202442d420d871a4c043fa822901a21db48ff82d505b9082e03f807d004e08ec10e844c83ef020c0a6838d020601dc2ca80b7038211a40a3836f0d2228a420882c723fd070622b843d13b101de01c807f00fa06740a691850c5208ec11e880d0d3e051c04180d50c5201dc2e68047122a44f427c846e8207020c01c838d00fe06740a68bb31822070460491850c5216bc06a823b047220345b98b9305fe0ac40fb8147020507de04186c9028e11fc2ff81571f3a079e0878a5c838330445d989e3007202dc1c6814d080610fc23481c126b607c41c28c27061624820e0cc1116e60bfc144892120ba3eb48ad84a9205e41e416586e520a5060e219882a82d313e45d840398072182441c414d853218241ec413d8106061c077822c81cf48cc29540bd882622da05cc08309ca08da04fc0830179015610391b3040e334c0418183042a39c4106813d0b4e05a40a680e7013e0dec014820722fe078c03c825903ce474c3028eb1002a01540428ebb017218fc31b83f307fa3ae444c8b410ca21fec47a826f0fd20c620c1c16901ce04f41bd82071d82082473893650a4645fc0f1807904b23ab48ae82d70596101c76881e7002a078c1bd80790c0a)))) (q (q (q (ReplayFast.packedGroup 6 0xc5640984ad00ea33cc37382d719ad03b612880ed015633e2076c31501da02ac728427384e61ec2055c63d11863a149d285f301550c5625684ab1c36385406fc63d01861a8474293a501bd03b607685a9012503b60768e1a84e705bc1bf40ed8c7a230c9d285f30b0203b46d542518aea14f42cf85a9034b12b404940bd800a014402381a50aea02f411bd2c70b3d02f62fa82370af607b42bc86d50dba02f425082510a6621fc28a81a30c3a0f8205ec0330bea008c28980bd0f6220fc2cd8fe500be09ca128c4ad0942168422e8532817b1cfc11080bc846f17d40f685790daa094430541ed8ac2157c0b083fd094e3eba0d2c0050bea066e14a80290aca158c2af860b0c7e053436280f3163e118c595414d8aca15842af8b2108c62cb2002d2c7000902b604384cb22920f8a002c005008e1a140568576817b109c29940ad85a60984239409387e6132c3e48c88800b1a140238005017a098401c83f3012637041698de88127066c05e8005008e024c130803907e60ff401980ad0d0a05340d28dfb004610a46f2414d9ba6008c0a641a585a6011a0cdc0bd000a011c049803907e60ff405686851cf2373472582150d2617d418a8e310826221c2b285630abe30cc61784f1187105366628dba817b0984023868503da36d2056c685008e08dc002868504c218f499b803907e60ff431e8dcd1c960b7407d8285195e16e40568e30800b024c05e863d000a16e42ef81a50c7a16e42ef85610ac6157c0cd84f318960534484419b8c7a15942b0855f188230ac0a6c419029900160288093017a18f466e8ce1000a066c0d2c56309fa13dc5de8c3d054a27ba0cdc5650ac6179c2ef82070b7633040b28259198d0016670863d0b92001437d819b034a1bc42b1855f063213d46288bf10c660edc41d875b01d227e218cc5c9000a1bec0cd81a50de2157c5f58c47076e18cc41d875b01d227ca05ec0510d0a334466e8093049a011c67c82150d260c5467080bd0bea17dc6728cc70ea61f4c3db877f0f56208c41f826918fa330410e8b98817b011c028868519a233e4349855f017a098466b83630dfe1b74441872f17a102f605e805119ba33e43428cd1008e1a4c3568cf919a2085418a8ce108d22d744ba8419257a07cc3338272817b014466e8cf90d0a334410a80470d260c5467080930c0a18dc31f80390d5a0c6467983f1017a339218cc5610ac6157c2bf92eb18b200fc6294315876a21a490740bd8aca104c05e846709e230ba16fc3b5078638c416f8cae85f315d42bc83fd0b3d09460c880d8807f03cc06e851b007e145c2e2825081271a140238051012608de6da826103d908ce0a18c9a83db0b4c6ef4093894e07b46798039094e1284735809301fe15e424c83f31c9608cc31b863f046d08ce2bc83f31c9608cc71880791b9a02b40a18cae815b084c07080ad05c108ce27280bc83db128424c824d03da15d4677857f02ee00e4672837d0466331c3a987d30f961dfc3dc882304d233041ba8ce1241e0b8467c856d18f908ce2b085630abe17dc11942e7882e0502119c46f02d62fdc5f8863f0a2e03ca0f6c4a1095a07b42d08533008a03fc2b0803906fa0fcc29e85f50bd614541d3820b13a203842cd41ed80720df42b1855f0afe11bc0b58bf10daa181431f80f280470ed4011818ba2a6483a028c26300a101d62b0855f07e21512028c07500a2062c9a581dba30a35e20c5c029017e15842af818a8127129c2568d3080eb01d4028855f0052024c23391850c124a1a049c0290c1201d4231934b0aca158405f9113164101d603a873504c60a5417c91d680eb014413180290aca157c5919185250d0146014825d0abe0144460804b24ad01460148ab50baa09742b2856100a202fc0498463269601d4590409382b600a42b285630abe2c8c59580d503d9014612e8ab5052a00a42b285630abe024c5918b2b00a208ca049cab503b6024a03ac6d123e1011e023807485cb0974017404780720b9472a8527258e38841fe8e7f008e331471d407388ce1fac2c181fe808f4b1c7108047196a00ac02983b705c21efc3a780e100e50b9617192c71c410b8e1f9803884132d04209809501320b92023c20900be149c01d82e31caa17d45a08413008e0254172c29908cd082671d93991bb20b8c72a80c90aca158c6b3820902ca361412c88aa85c700f4710803907e601d2170c5650ac6014c1db839a85bf2214140c0950501094696b8250818b03142fc42dd8c7a17d4234846f082e1054397828104aa194436281688597019408f42c784820fb2065c07f00fa032a159c33b12b10ab641882f885532d5c304890e846b023c362823485474cbc02992188533161c1064293852a09e46bc429180de07240e3897a803300649868c6085174da49868597003217ac210820a8107020c1974177810605da06ec08301b90a1604184b88163020c058428381061f0a061c08301850a06041849480cf020c033427f81061152139c08308f1036604180d884af020c2d9425581061572129c083120109460418250849f020c357424b810623d2120c083097508fe04188b88477020c469422b810608aa11bc08305150806041820081bf020c06f4235810616fa119c0830ef10866041850a81e7020c079420f81061d5a106c08309d9050604181408417020c23f42058106) (ReplayFast.packedGroup 6 0x934056800f00620282056d169020d01d601880b10046000c2b1855f015a03b452d8a6f149a01bc083837d07ba105403a8a690db219ac06e40ed81da00e4011800f00060ff43718df681db02ac007816d02e634c2018c0ab0062064c3718002815b119c05840ab815602b40188106815b05740ac80ad015602c407691ed02d606d42b2855f180e000c3298c3f085d03b60ae81590a3202b42af8565180e000c05886db01da10740a0415d82b202ac00186e1269d056605680ab000615842af815909a6041c60e41598ac2157c0568c4100462fdc0aac37d183902b605680b10156000c2bf84f9268a4d3a056c04b001e13e405641078046003c1f983fd1c95037e025885c8157000c2668003016217d436c80df0ca646f4260851f0a4203cc20a80aa81bf000c36c80230162000c08388e1082a055406f85f50da603ca06fc5630abe037c5f841558bea000c39786d3032a023a083c0b10afe02c400184d30a3a0b9c058846701ff15fc05840df8ac6157c60b837d187502c6018802306f60be401c402380062ff401140758bea02c435387450da605a2011c0030046386c2cf814d001e00c470a8e0907ea00e2011c0311c2a167c011800f01be326c1de8e0504123824014807481bf00c470a800f01be381407f803907ea38248b486851b6a085408380c91aa1041e2b2856302ca09646bb40ff8b3e00c470a800f00720fd470485f501fd037e001859f00be21e405ec6d90da6094c275808e80e7104c02f8072815b15842b18a6d02b2028c4fb40958a9a05740ea818c8047008c04a8d1b046e003c00185650ac2158c2af80ad01be38540b78a47149a292c522846307ea38241ee86d90d8a02f206fc2370afe02b42af8003012a008c68d800f149a05b43728dde815b08dc2b0855f015a15fc2a98bf6815b012c01185610abe2f8c5fb4023801e008c9ce8063059d01d61fa80ac8047000c01184d51c09008e001802309aa167a011c00300ea037c01181071c12053637086d30db205a40cf818911c210540fb4023804608ca06fc0751c36483c08380df1c11041e00187bb0f9a132c1fa86e11c29037e2fa80df01ff18240cd40df8bea000c2b186e10da61b8c36c8e151bbe05cc05ec46f08d2012c20a80f3149101d626a8002801f000c03a8cbb001e135466e400f8072003c001807519761b8436986d919e60fc424d8ce519de17d40cf9345098203cc3128521015723dc0a0400f800601d465d84cd0aea15942af80ab268a194c27386e10da61b640078cf3011e0fc43108ce511ee30ac1b9858702a9003e05580751976000c9a284e519c215842af86e119e6050c2a28c7d001e203a055c039000601d465d84cd0aea02ac67280310da61b64470841504fd02ae00183f10dc233ca03ac0750932000c25a8cef08fa1fcc40880ab19ca17d405e8cf30aea15842af819b04c2335c0b88548817b01d42628002815701d400180ab098a33ca055c0ab19ba0fc401c40ab80ea13240014075800601d467c80998d5602c203ac03119e601d4670809519ba12a4028409597fa000a03ac03119e6000c03a849f095233bc66e865309ca46041c54075812a31f40188cf3000601d45fe8cdc80eb0f0c03a4095806233cc2b1838d19ba12a404a81970f561fbc23e8cef09ca302a04ac575071a33742b2855f07e233944428413012a026414c8c2a80eb15d42b28bd717be0fc42098ce480a30ed4023c18b0b2500c63708002804715942b181e4801f1ce4170400589ca104c1d58909020e161c0074003800a014402380bd258e008c01880030b3e337468d80750dba037c31b80ab01db131c0d1823b08f6139c28b808e81bf4b1c001859f008e001405e803100a233740118d1b266e01d2055c039000a4b1c001859f008e02f4018805119ba008c68d80750afe157c014814d1566176203ace1507ea132c3e787cb0e7e1ee403a8e11093a088203ac59f00ea38142b285630156483c1cd839922b2386c02985ab1aa218f42f18223193502ae2cf80751c0a02ac06f859f00ea38142d185f10422050c70d83bd1935037e2b285630b560e840298232815708cc2ce85990b3e0ef470d863d04ae4ba203ac0ff096e30fc27285990b3a0ea424884190366070c2c28504800700c417180310046001402880470aea32ec00184a719e6037c0288575008e001401880231976000c2538cf30afe157c67c814318fa0f0c0148b08800715d42af800319e615fc26380291649000e2b0855f07e23ebc1f885a90aca15841c3800307aa1f3c40980748063008c96380bd000a01440238ce51c12348c0768e250a7a07b472580330afe02ac7288161078600c20b0c5630abe0e0467f8bf081db02f429e8047000a014467292c71c1207b4725855f0afe02ac72883b517b62c2405289d2810f3a149d282848063050c6514023a58e02f40028051008e15842af825101da0c5401880871c1212b40118e25034a392c0b083fd04e50696297810d0afe1b9c214816d005215842af8b2d164a15440374087808e014400280bd258e0c5407685a5034a021c2558e150dce011c9638051000a02f407685a5062a069416b4087862a021c12885650ac20c743e783db0bd2066a18ec31501da16940d288130632385437382d785ae377a18cc5610abe0fd4326431584a2337467283150f9e1d4c66385f70335)) (q (ReplayFast.packedGroup 6 0xbc01c80e1042e0fcc7d586e100e60f3c029805480e700dc7d6802f06f612640bb86c880af00bc01b8fad076e01566628fa8805f4b1c0178f1d1f623e9c020c3fd007100be9068fa71f6200dc7d680191d3e00e41f88fab05b64d2c7d48403076e00bc7d9863d05ca073a017c0191d3e00dc7d681d90c5a098c0174037806e4b1c7d34037806a3c7401c804107d63eac1318d56806b0fe401c401980320a540f18035044601540c8933f04ee048a01ac039003200f47d38035006e3eb201acfb3007200640f18207007a3e9c01a862d043a3e2c02b8f1d07e60ff47d58fb1115601cc7cb8fa904d207e202bc019001d00d601c8019007a3e9c742802f00663c741f983fd1f563ec401a86e71f523e941da834880931b64047403787f20fac78e82eb1f550066024803d00323e9c10390dd00ae18f402a8fad00720b3c1fc8081006e3c7202bc3d70195006602b8fad007a3e9c0668019044600e41f582cf1f5602f608a89c68033015c7d6803d019a2a7c44780190815015e31e846910a64ab41678055807a3e9c02a8191019a3eb401c846f27560b741f88faa80ab00f47d38b991f520ecc7d6863d0bce214c07b8503034d012630480490b3201547d48fb3019209643b3803d18c60b3a02ac0490b3204ec2e2805f0b7a2dec12c8261017a04141ef404980923ea498684f9019501267d9802904c6032412c8f1d1f1601547cb808500ae00f42f78fa71f560ed4140804881af165c06b40d9a7061002066cfa7077e0ecc7d9845f1f51032e23783ef1f5902e637b8038816f114c8c340b58d4607f204fc09f078222ba011c7f70c061664011888681631fa40dc40198a06179c27c81d7249a4f4429a80190ff60362056c1cd1ac902ae3049190813f430c85983bb1df1024e91d8504811b187c30e811f05964f4c0eb8b54811714e44aa404d868a2bca019c04d00661b84371925d1a9e064a03fd1cf239a172c065400380061da2028c003104d01360e983af06a200cc02586e10c12098c2378039009a44841634033806600e409f860900fe01441d7804b0c0e221c1f782cf08de2d74389837d04c604645ab403380fe35e40458033032201443ef872d00fe1b5430181e92506004c11688ff00b609ba045d25d00a200cc6a7808c81071104097407f80a200cc041808b00fe353c0468113022e22740f98093050d022e0e9808300660d440ef80fb0306055c936407f811601fa049c17d0226045c28381408117074c041815b24de0d3c121808b031e31bc3cf407fa67e0a5403f408d83a606340d581b50196475203fc1d301060144019858f04f207cc0da81bb019a07140c0818d00fe027a045c6c70c91020e0198083016e022c3738d4f1d0a191a045c17f0066014409f81df03a61b9c2ac804b016a402409d80cb00fa009c06a88ed0daa1b74303850501e604c43ce4083810618248d340838066012c08591a680a3022c041803300a2086c113804b013618dc23382830a09022e041872d0066014415640838066086c287933f24de231203ac191095d014618b803383c645fc0194047809611ba019c351075e1a146a791b310c100c604d850480471b4c041400f800a338a006c1910bbd000e6a78002800b022c046820a800702c4018857f000a01d4058800f0046000c2b0855f008e0ff4006803302de151c40987b1032e08240a68e36806702c403a80ab0412347a006c00f00460ff403a80ab0162000c05c800d029a34da006c00f00460ff401985650ac2158c2af816f0a8e203c40a88130e721d7c3d88c710b160e840068110808f001403a80ab0162008c6988047012638c402882dd1cf1024e05880310b0a01d4209805f26d207fc36286b0808f02ac698800500ea02c40118003195e011c0728e6b08fa1fc43dc82e1041238c2023ccaf015634c400280750162008c6e680931cf20f0c41f8047024238c43f68d5e8127000c6578023001e159435581fb0322087c2ef8d5f0b72038421a8e30800b01d401180ad0952128c73580051c62024c73c85f500060ed432980b103360b3c12c908101db46149e14093804602b425484a31cd6024c00140ad8156008c0078d3107fa126c69680051a3e02e40568d36800b01d400280b08173008c2d3800f00660ed40c58382815b000c05580231a62126c69680938ca61264733407580ea041c055800f0046000c2b0855f0126392c691816f0952151c40987b1032e0264728409380ea041c007800309961f3c40980ad0132008c00780930b4e02ac73c83191a6d02b605880310b0e003c03a810709961edc3d580ab0046000c24c80ed1a62126c69680ad1a6e169c0ee83d319020ed405c8d1e815b01d401880b1015a000a076c49900ea00c40588023000612a42518e6b01da39e4056c0ad09f24bfa076c0b10062161c03a81070046000c2d381dd13fa32bc1da8e31017313949b4841b017102b632985850d5645ec362891b0362139c17b407581fe00c601185610abe00c45fb81550ac2157c0188c41006215842af856309ea312a018c039006201d4011800f0006157c05189d306fa13144f940318abe00c452d80230062157c03a8003149a0df42628a6880eb00c40588023001e157c03a8159015a296c0768a4c82b302c400780230abe27844e980ed87fa041c16f863d1cf102b600780a1814600e203ac55f00ea) (ReplayFast.packedGroup 6 0x14bc2a580a0819b00cc535834513ea2fb4281886b188d028662193cf00710236391803314f229aa039cc4713ea0234924404d93ea012c53580a11d661cbc0eb8589086227d406c82a917da140c62484f9187a19cc14f80cd009629ac0e680d101c60da43d187a50f1e1d943ad8073009a0d340748b9700da054430c817516ee043442b407388620e2403940e386163122039cc4913ea1e8c3d2878f10861d6c02680e900da00942e480730d3501364fa81a1018e01346168b770a56038a06cc7290e46311c2818c48811b113c01c404d818e0aa42d78c2c801700cc005403f83ea4ab2005c0d90c12110c06c8191062e05144f58431001600a406c8443013606bc18b819105fa01bc594804d15e6260c5c68723164a4d4c58e8113018e01b490b400b81b2180c221809b017e18dc0248317001600a401c806f0a86043c01f400b822e002c087808c822f045c33284df163500fe06c863708860644793857f007d01260ca804881b304f428780d8825f04bc07f413d8a1e4cfc09e850f0e5e4cfc0a686e10b1206b4149414d8a1e0534742873711be0e2499f84431af21dac43b8063043e01e20a6c9070e5e1b9c91d933f027b076c23440b18d8e0a6a01fc63f08ce156c30180b1007e1412058c603016104c61a6883c822700dc39681130c86182414a4113828a0bf4233804b0c7e00e401484f909fe140c30480ab052201bc089834915da2c145868b030ce60532089c38902261b8c36b8187117e01ec08b81ae82274bac36f92eb11a2009410483ab11922d442b4409d822602747684113876e0f0c82040cd827a055455c80cd022619cc0988ab712e6071c3328a9b068a0c2c6b240cd819a04c455b8503157614fc4b981c715363e44014834510362a043b180f7231e053c2c840cd82622adc2818abb0a7e2a4c08780cd1535055627c8131156e2aec29f84fb0226441454d413182622ac20a4c345171904c60a481311535052627f8abb17a600cc5059057153504f60198a0a82630c2c2808112819b05e48b88f9080f301e4066408b81160ad2056d1ff06ee02b2066d2830d7902b68ff8fc507723f3a045c08b12c1027e8878b3d051a26d203cc0390c121af40648d4f0286096403c82611452192c1b180ad0dc2027a056c14307da064c1408651138e0ad49b1826b08960aca048c5b70019023e0f1808f062235e40f1808f03e20a5413d81bb05e602445978afb13124a6c384867125324a840668b310616012c0989373015a198c0a040cd812229da047c1e3027a0c5c06686c701222cbc57d804b0262023a066cb3101222cbc025806f15f6072409e82fd15c20d045758b7d0f461e84158878f0f2a1ecc3b981eb045e21da047c29501222cbc397808f0ce2012c03781c9027a0bf40668b3109fe0534593413d95c202445978afb027a0c143a4413d81222cbc57d814900de072427f84f90a062c9c59888e30e5e04f40a6c6651ac904f60f1833506821b1c2d681410c9e1a2c941813c829302440258b2e81232bec0a4830b05fe2cc40488ae08293052401993b900dd05266e180330261050600986e8825704ac1644135883611a2098c345068601ba097c44b060d04ae04f82c081af0c4406b412385da4cfa090c029054d03d638480f4823b1b8436c923a823306740c441178cca029e02c898b014e258a089c97500521824541411180660d4a085c2cd136d041e27d8864820b311c1528bc0820708f413840ff919a0704604843f13c50396456906481b3078c06c8317160d03660f18311005202a406982fd006601bc148876b060215f440e882510861e9c53c8ad515f6173c1bc40d380522302066c2950205032e181881c81531c8c38f8afa814b064c135808d805201ba02dc5b900190126369804880b3028c052806e80371b8400d80a9043e1f8200dc0d700361b7402c88cf0c0e17dc94c8d7880b31c446ad805a8037035c095819100461824301809b040617f406c928324ba0232009c01b266e1b9c02c8013023a006c36a86e105420b3c01980cb20a6057c47740cb87de0ffc27c8915060e0a3a03bc9d717fe0a945d340598066006c99b8dfd00ee006c06583ef00b1032e06580bf01fd032e37386e107fe004c2fa916b0bd605241874077802600cc45d4059817e3d2200dc6090036008c00981e3059e27ac02c92ea80371b7436a8169001a004c03b863504fa4e92009c6dd0daa004c02980cb1bfa28a436a86dd037e1014661801b0c0e4c340798629261e1b8430484f502861b245ab40cb826a006e00d857f003615541c486dd0daa28a420281bf0f01006e00d86dd0daa37f45148405037e330c065801b10fe3a149d2860b037217d429680d28197006c00989ea803711bc31b86030372186c00985050136078a009c0cb0daa004c2bf816b00ed004e27d86e1019a06dc31a887f027e14041c480e500864bdc20f8013003602ec07fc58d00710396066863521ba140407280fb8a060fba072c38904523c02066c6d500ed032e37085f9004614041c4818514522d94202409f85a60b44005408180de05bc00c407398920c2c5e140578b2e003202ac09f1c4d014e0b4800c806f0644027402f8a9e00e2006c00d0bc9006601780191bfa3e9a00cc0371f5a014c31e8d4f1e3a006474f803907e63eac8b4805704f9014e7d980191d3e353c78e80371f5a))) (q (q (ReplayFast.packedGroup 6 0x31c33b812500060ba201ec2cf0ed60a8400381f303be058c2c8400785420c5c150876b00d600744db82cf255a2e7406380c10d1a02f45af820704ce0144116806d03be06f45c182b10a062e8c2368725007a000405490471fe216c42d3800708a200cc1188066815302f416782a10ed601ac0ef81bd10121fa498085f880d70b3c3b5801d136e01440358045037a2e0c019806711de05442818ba30e4a02e2035c2a1062e0b3c3b588090542191408a801d00d62e0c11c82b904ea124c1e8406b8152019c167876b10120a8400e92ad173a030408a80bd16be26dc15883cd0a0213ec0ef8263071208a446a80d10a060f44087813708da01ac0848fa081530b3c3b582a1022a077c348883280a32e9400ec76b05420b3c00e8051015208e41d8810b01c902a602880d913aa007415082cf13620cdc05483b1134a042c5dd87a30f1e186427d89ce815301444d8822f0152269408580cd01b307440e489d30096256a066c2b1066e01444ea8bbb0f4200cc3ca877300cd02a6167801d26b60a82028c01d05420b3c0e682a501b6014405480cd045e4d6c19b8b6905fe0ac4019800b00ce00643b9810f0f2a23543d084ff01d5033602880a9054a073400e82a1059e46141d88be516d2031c17f80e316d20ac40a880dc80a300743b582a1059e08e406683b106c6039200ec2cf0542007406c876a803b014415281cd00ee0c2c1508207059e099c5b480e901520cdc1588b7d0f461e84019800b0f1e1e5403392ed0c321dcc00e87bd045e018c81640e980ee0c2c3b580e5059d014603b830b0ed60b3c05e805101cb002c2c8834d0d8e06a40da819924a617fc0a0405180ee02f44d2805106162b7c16789b1066e0ac4019800b00ce006453c8151021e0f2405588d5024a13fc4e7846d221a1fd481740bd85421dac16780bd26cd0146086846501ca03b415286bb134a040403b8675054a2b7c3b582cf06aa29e43d187a10f120144074860f13624a5c4e540ed95be01dc022810d0ed60b3c23280e5054a269407682af01fa4ad42838239056e09d403381eb14f2497c3d940ed934a119407681018066256a076cadf0ed60b3c53c87a30f1203a409889b081d30d141e240e588ca01dc086876b059e27545b481cd01d203940668b7d01521e8c158878905b103a64ea80450ed60b3c00e80fd256a293c2838c5e81b701144ea876b05420b3c06d80fd0a0e060c38880e9256a033462f834500cd03a618981e681b70a8416780db03e20bd206dc9d5059e1dac07280cd01522da415880db02a2038a072c335066e06645c740db81b6038e0198a4e81b7275406680a916d20bfc08681cd09f62fcc30c811b0f22036c270401d855e0a9456e8b6915be01dc167915b068a29e406687a301520af415d878f02a218642cc859d003a04040558bf3075a13ba06cc31126cd03363b582a5059e03345fc81670b2103363b582cf019a0d340cc40cd81b2019c0a982a505421dac1678239019a0ec45b4929717ca031c0e682af05fe037608d84fb17e5036615282cf0ed64a5c5f2834b056e29041ce86cf07d22fe401c8469025e4b9a066c077059e1dac11c82a10616002c94c86890d8e0d343818131122e050205ec3110541000e3c7800281574ab48c281eb045e1e643d940a997060a945c740a1805206443048033013602ac0378b030016008c3f380391176004c2a18f4a813f028402a4095a1aa128486c40818e4e02a457e4061a26a0002023c0470426085478540479db6085c83d403184b2018a000c00100164174130908b05a60b4486180611f91000614a8047010248940f18031043a3bc40198207005235e40fa81f31a9e0c9c7af901d020e15ac042800081030204023829513d1020602390c10052023c3b585cf160d011e018821f03c500c60f1803103c6002c9e44031832208a499f8ef11ff60a5480e827704d2464401481331ebd00ae04f8b3b1052027c5c3401f87f6153c2fa802b0062007c461863d027e11bc234872f082a104c12a871d0ffa16dc0b483fd04321b1476b873d02e60a7421d401f806200ac00f831b0c4d00c6018854f0bea0fec023846f08d2182c20a84170e5e0b3c13c80bd03ea04640914047805600c42a783fb023e18dc31f87ed059e17d40fa93c3053a168c8c283910346096412440318a9e0fec0f182a10c6e096407682ce8057153c015854f07f6104c0188691008e02041b383fd0eee41aa040c03107f6153c20b841501021dac26d82ce8103153c2fa83fb05020f9c018846f16ce050c1228067949e256c1528a3a80630fec231863f0c7a153c2fa8413082a46cc14083e70192092c06e87e90061011e0158417082a41847a1846f0b0e16141408067008e050c014808080cf17d41f391b31e86050c00c809502de022c05e9367252e07d4115811901c900ae140933a803f153c1fd90611e863b5c0158067023e18dc3f680e1003e03349e182ce819b3b5c83184030826416400f82170545019e76b84690826007c19c826104b2413c8c2803302e610ea013c02700ce1132060cba5088a26da050c4ad07c9023608289f280e70304026cbc3009a038c03984fb187901ce1548073188e136402680e313ea4d6c5bb8bed01a231d43a68c2c80e7013428180e2809b0334624808d0f4a208403980cd189202343d28765006629ac4fa8345009a) (ReplayFast.packedGroup 6 0x3540678b57048e020c048801c802304d4127400f97c213fc06f91350a06050c27c8031001e00e400880030892112c3328a008023000c019866f00222192019c08925ee0152018c0310a9604e40eb8240806307842818143009600e401b8061226a16341f986e1005243940308037057e22441e1869314a2028c4eb400184b64614000402d80162362014c0230185006e005801a8027002c0094021a25202d200bc0231219001e005802f004600a4047802d000e005c019806f0522034c0148081160e078c001802b0602052405b81eb03e200840658ad4805b00b458380330052023c00b800703c613fc3978eb30cca000c01585cf03e200d457180b1210a103c2d6402d960e00cc014808f002e001c0f183530d8e00b427f872f1d6616b433280030056173c0f88ae3081e4212016c335005200cc148808f002e001c010c0d3005202045838003060200848ef80b68043078c014800300562e342e781f115c602ca00bc0231af1001e0f18191052a35e4003821f04f5001e348925d07a1001600590ab22a21e1c2e28a7505e10006000802301fe0cb40014001804e005c13082591a9e001c0018037000a008c00592c70072000409483f3015e212c15f9097204603840428120800f005c0068261000e4cec3d7936d07fe00849c64017800e07a492e9283002e00b4005800d00520a541868ae30e660bea016c02d272e353c005800d0afe007c01c402da4ba353c005802d014a1b846ea402da5064e5c003802302220c9401d8876800f009c00685030062001c04c92c70006002c002805b01223c040738041005900c627f800c800f4b1c002800d0046002c00384f1000604a403c822d1249001e01880050046002c0018007025200aa018c00d023a00c40028023001645fc116803b8252000a018c00d0016075c002802307a24754186820d00f2119414488d4805f140c006402d8d22010a013c02308d1007638b814305dd00560118e84801b0034011800b0066005400e887f07de11bc03a80bf007200a414a8003006e023c03785d9014e01642a081cb0b9e44dc41b90f30c22260400d823f004e25da00ec00b002a0074015800d004611bc062867d243e00ba00ec00d0046021a00ac1e3001b008c2378003003a008c00583ef258e00e4000837d001a2d5c00a802b0ae601e200ac00300720034963802307de00ec005805b0d223c040168246801b4b1c00e803b004600c40068e1d018616ec01f8277002a09741554031a58e00c403c401d8076008c00585e72366000c00c8975003a0fbc963803900f2011c202800101a20c2c1be8b6a8087027c0004041808a00cc030912f012a0edc459403b8016181c003803b052e00aa01dc0230072000c1f7846f258e00041be80070c0e00cc2e485db04aa18342808023009a02341b5912a80570014116402780461d3200ec02308dd006601180f6800f008c07b800b0046007400c8023000d007627d80d1030a4b32003c50309f6001c068846b003900660118019255a1f84395809909f6140c235910d0006010c348919322fe188c28485d11e0100660118322801f01cc01c844911b500169418023000a4cdc01180051bfa1a440a580c9000601e4199825900c623b412380128013022c5ab802b021e03c2002c023250604ec01d8147019246cc03e8005004e050c132826104ea09dc3b381b50e061c2c31c86e8800b46cc004803b028601f4002809702960324045810f16ae14041308245048e215406b8683103d00269638023007607a400780c9257a46cc0a1803b00fa001404b808b007609941308009067e121c015400f8296050c00c803b236601f4002809700061a440648023015a0994199806310ee022c130826b01f6091a002c00f000a46cc0a581430076097c03f80ba807b027481d9037077a3b3201ac023258e423c01a846f0afe00f485392c7211e01047ab4035a58e42848478d4f006a3d5a01ec0390046464412e846908de4614001837d09fe2d5a01bc03706f6013c01e81431e4601441128f4905aa3e0416886e31ea90146001804f006e0dec9098b9900f1013e005804f01323e02027cf49009e0b54791404f9e9202647c0930705a63d5201ed213000500de9638f5e805b015c01688bc805f4b1c00e4023805e002c028861d006e18f431f84630c06008c027809b007a14141008283025a03cc0f784ef0d8a1b5c8e58489025500de01b8003005e4b1c03c40518c124a0c304802f0006078c0c880511a9e4b1c03d802925d600cc037805f02de497432e405f872a26ec1e18c3680a300bc0f18191258e1af201ec00b01ae233a017c00b005e187401e811f00d2199c102403d805e1874396800b00be46cc0c8809b01ea081401181b90cce0a0c2828463012500be96386090e5a002c9e9811f1ab2017c8d9800f0046050c04d80f503fe213c24593690daa1b4c11a84e5005e0d94295401d80f2000a003c5010711000e00180a1009d000e0018077003a02f45af89b70ed60b3c2328007174601c48bc881d103600cc072878f0ec6019c5c1861902f62e8427a88d4800f007400182cf0ed602f423289b700ee012c03380e5038e012c2328b5f170623bc158815101562e7427c80c702362e82001c0330542001c00e803d1706019c0a889b7038e07ac05e8b5f06b21dac16782b10206461427d8b9d1742)) (q (ReplayFast.packedGroup 3 0x2c008c02b00310016003800109fe000c00283ff0c0e009c3148048800b001c001872f0022181c0138629255a245401086890009004600380030586009a003c001005e13fc3978015002e1c6a000c4ff0dc6012c003800f0002140c008400380164b1c397850303ae13e491d80030daa004c0148079041e0a2c8ea4013802600bc184801b08c900260118008803b008c97440118046022c5ab812716b9003e0a280038046000c007857f226a078401c801f0a0613fc0a18011003a19bc371802525860b1401e401189fe003c0eb804b0021007601c84ff001e078489a850308d2075c025857f003e037c022912f01f2) (q (ReplayFast.packedGroup 1 0x22003c0070026207c0058005005e1cbc02980ef0021004e000800700060014017872f0b32007438d819d001e161c005802d002609b402e80648027) (ReplayFast.packedGroup 0 0xd000615fc00386c70002001427f804b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30229 : (runProg 6 (evenMask 217) (s30229,get4 s30229 0) p30229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h96 h100 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,Z7361,(R u1 Z3 1)⟩,⟨(R Z966 u81 81),(R Z4901 u72 72),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1950 u54 54),(R Z5789 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2745 113),Z6532,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4044 u72 72),Z7677,(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1184 24),Z5205,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2108,Z5959,Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6700,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1396 26),(R Z5374 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6100,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3249 127),Z6853,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,(R Z4791 u72 72),Z706,Z706⟩,⟨Z1734,Z5650,Z1734,Z1734⟩,⟨(R u108 Z2493 108),Z6338,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3538,Z7021,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,Z7458,(R u65 Z28 65)⟩,⟨Z1005,Z5084,Z1005,Z1005⟩,⟨Z2016,(R Z5809 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6567,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z261,Z4204,Z7715,Z261⟩,⟨(R u24 Z1200 24),(R Z5269 u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2144,Z5996,Z2144,Z2144⟩,⟨(R u108 Z3105 108),Z6737,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4580 u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1470,Z5392,Z1470,Z1470⟩,⟨Z2339,Z6136,Z2339,Z2339⟩,⟨(R u63 Z3270 63),Z6891,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4811 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R (R Z5711 u96 96) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2537 113),Z6422,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,Z7100,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3858,Z7602,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1058,(R Z5143 u96 96),Z1058,Z1058⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨Z2902,Z6603,Z2902,Z2902⟩⟩,⟨⟨(R Z298 u102 102),Z4288,Z7751,(R Z298 u102 102)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5315,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2172,Z6039,Z2172,Z2172⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6776,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4664,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1508,(R (R Z5455 u96 96) u102 102),Z1508,Z1508⟩,⟨Z2363,Z6234,Z2363,Z2363⟩,⟨Z3325,Z6971,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4854 u72 72) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1831,(R Z5734 u96 96),Z1831,Z1831⟩,⟨(R u113 Z2634 113),Z6463,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3652,Z7125,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u72 72),Z7648,(R u65 Z126 65)⟩,⟨(R u118 (R u82 Z1120 82) 118),Z5166,(R u118 (R u82 Z1120 82) 118),(R u118 (R u82 Z1120 82) 118)⟩,⟨Z2055,Z5883,Z2055,Z2055⟩,⟨Z2961,Z6642,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z365 24),Z4360,Z7797,(R u24 Z365 24)⟩,⟨Z1343,Z5349,Z1343,Z1343⟩,⟨(R Z2212 u44 44),Z6067,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6826,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4765 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5599 u96 96) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6280,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z4872 u72 72) u102 102),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R Z1918 u102 102),(R Z5762 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2695 u114 114),Z6496,(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3684,Z7155,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7387,(R u1 Z7 1)⟩,⟨(R u24 Z975 24),Z5069,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1990,(R Z5793 u102 102),Z1990,Z1990⟩,⟨(R u126 (R u118 Z2794 118) 126),Z6539,(R u126 (R u118 Z2794 118) 126),(R u126 (R u118 Z2794 118) 126)⟩⟩,⟨⟨(R u1 Z213 1),Z4144,Z7689,(R u1 Z213 1)⟩,⟨(R u24 Z1188 24),(R Z5212 u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2122,Z5972,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6713,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4524 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1405 26),(R Z5378 u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6863,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,(R Z4796 u72 72),Z717,Z717⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5663 u100 100) u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2504,Z6402,Z2504,Z2504⟩,⟨Z3566,Z7033,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7567,Z35⟩,⟨(R u82 Z1012 82),(R Z5091 u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2025,Z5818,Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z6575,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z268,Z4225,Z7733,Z268⟩,⟨(R u24 Z1204 24),(R Z5277 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2154,Z6004,Z2154,Z2154⟩,⟨(R u108 Z3109 108),Z6742,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4600 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,Z5401,Z1492,Z1492⟩,⟨Z2344,Z6143,Z2344,Z2344⟩,⟨(R u63 Z3274 63),Z6898,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4831 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R (R Z5717 u96 96) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6440,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3620,Z7109,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3863,Z7617,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1074 u81 81),(R Z5151 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2042,Z5850,Z2042,Z2042⟩,⟨(R u49 Z2921 49),Z6614,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4304,Z7758,(R u15 Z315 15)⟩,⟨(R u26 Z1292 26),Z5319,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2176 108),Z6050,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3162 127),Z6784,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4696,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u26 Z1517 26),(R Z5459 u96 96),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2371 u62 62),Z6248,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1843 u44 44),(R Z5740 u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2647,Z6468,Z2647,Z2647⟩,⟨Z3661,Z7130,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4000 u72 72),Z7654,(R u65 Z130 65)⟩,⟨(R u24 Z1130 24),Z5174,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5907,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u126 Z2992 126),Z6651,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z375,(R Z4436 u102 102),Z7804,Z375⟩,⟨Z1367,(R Z5354 u102 102),Z1367,Z1367⟩,⟨(R u108 Z2219 108),Z6075,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3226 126),Z6832,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z671,(R Z4771 u72 72),Z671,Z671⟩,⟨Z1629,(R Z5614 u100 100),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6292,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7001,Z3460,Z3460⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R Z4877 u72 72),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1923,(R Z5769 u100 100),Z1923,Z1923⟩,⟨Z2700,Z6503,Z2700,Z2700⟩,⟨Z3690,Z7162,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,Z7423,(R u1 Z18 1)⟩,⟨Z980,Z5076,Z980,Z980⟩,⟨Z2003,(R Z5799 u102 102),Z2003,Z2003⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4160,Z7696,(R u65 Z227 65)⟩,⟨(R u24 Z1192 24),(R Z5236 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,Z5984,Z2131,Z2131⟩,⟨Z3082,Z6720,Z3082,Z3082⟩⟩,⟨⟨(R Z481 u12 12),(R Z4540 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),(R Z5383 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2318,Z6124,Z2318,Z2318⟩,⟨(R u127 Z3257 127),Z6871,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R (R Z4802 u72 72) u96 96),Z721,Z721⟩,⟨Z1765,(R Z5676 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6408,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,Z7062,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,Z7577,(R u1 Z40 1)⟩,⟨Z1025,(R Z5127 u96 96),Z1025,Z1025⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z6587,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z272,Z4240,Z7738,Z272⟩,⟨(R u26 Z1236 26),(R Z5282 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2163 108),Z6016,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3114 108),Z6764,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4624,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z5415,Z1497,Z1497⟩,⟨Z2349,Z6155,Z2349,Z2349⟩,⟨(R u127 Z3295 127),Z6925,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4839 u72 72) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5721 u96 96) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6452,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,Z7114,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7634,(R u1 Z91 1)⟩,⟨(R u24 Z1079 24),(R Z5155 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2046,Z5857,Z2046,Z2046⟩,⟨(R u113 Z2943 113),Z6619,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4328 u96 96),Z7769,(R u79 Z343 79)⟩,⟨(R u26 Z1300 26),Z5324,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2180,Z6055,Z2180,Z2180⟩,⟨(R u127 Z3166 127),Z6815,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4724,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1546 126),(R Z5470 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2381,Z6255,Z2381,Z2381⟩,⟨Z3372,Z6982,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4863 u72 72) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z5748 u96 96),Z1885,Z1885⟩,⟨Z2667,Z6482,Z2667,Z2667⟩,⟨Z3668,Z7136,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4012 u72 72) u100 100),Z7660,(R Z162 u12 12)⟩,⟨Z1168,Z5183,Z1168,Z1168⟩,⟨Z2083,Z5922,Z2083,Z2083⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4452,Z7822,(R u1 Z421 1)⟩,⟨Z1382,(R Z5365 u96 96),Z1382,Z1382⟩,⟨(R u108 Z2269 108),Z6080,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3235 63),Z6841,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,(R Z4777 u72 72),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2469,Z6306,Z2469,Z2469⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩,⟨⟨Z948,(R Z4884 u72 72),Z948,Z948⟩,⟨Z1929,(R Z5775 u100 100),Z1929,Z1929⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6508,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3699,Z7325,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,Z7441,(R u65 Z23 65)⟩,⟨Z990,Z5080,Z990,Z990⟩,⟨Z2009,(R Z5804 u102 102),Z2009,Z2009⟩,⟨(R u127 Z2834 127),Z6558,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4172,Z7706,(R u65 Z238 65)⟩,⟨(R u24 Z1196 24),(R Z5261 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨(R Z3095 u44 44),Z6727,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4560 u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5387 u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2328,Z6130,Z2328,Z2328⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4806 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,Z5694,Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z6414,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7590,(R u65 Z63 65)⟩,⟨Z1051,Z5135,Z1051,Z1051⟩,⟨Z2034,Z5833,Z2034,Z2034⟩,⟨Z2891,Z6592,Z2891,Z2891⟩⟩,⟨⟨(R Z294 u72 72),(R Z4272 u96 96),Z7744,(R Z294 u72 72)⟩,⟨Z1280,Z5300,Z1280,Z1280⟩,⟨Z2168,Z6030,Z2168,Z2168⟩,⟨Z3119,Z6771,Z3119,Z3119⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4640,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1502,Z5440,Z1502,Z1502⟩,⟨Z2355,Z6160,Z2355,Z2355⟩,⟨Z3318,Z6937,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1824,(R Z5728 u96 96),Z1824,Z1824⟩,⟨(R u113 Z2623 113),Z6458,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3644,Z7119,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7643,(R u65 Z115 65)⟩,⟨(R u118 (R u82 Z1109 82) 118),(R Z5160 u102 102),(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2050,Z5864,Z2050,Z2050⟩,⟨(R u113 Z2953 113),Z6631,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,Z4344,Z7781,Z354⟩,⟨(R u26 (R Z1309 u18 18) 26),(R Z5343 u102 102),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R u126 (R u118 Z3214 118) 126),Z6820,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4757 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5496,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2393 126),Z6268,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3395,Z6991,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4868 u72 72) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5756 u100 100) u102 102),Z1896,Z1896⟩,⟨Z2680,Z6491,Z2680,Z2680⟩,⟨Z3675,Z7146,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4028 u72 72),Z7669,(R Z166 u12 12)⟩,⟨(R Z1179 u88 88),(R Z5197 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2096,Z5943,Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6691,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4476 u100 100),Z7839,(R u65 Z434 65)⟩,⟨Z1392,(R Z5369 u96 96),Z1392,Z1392⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6091,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3241 63),Z6847,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4786 u72 72),Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2477 u44 44),Z6312,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3517,Z7015,Z3517,Z3517⟩⟩,⟨⟨Z952,(R Z4890 u72 72),Z952,Z952⟩,⟨Z1937,(R Z5780 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2738 113),Z6522,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,Z7354,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,Z7370,(R u1 Z4 1)⟩,⟨(R Z967 u81 81),Z5057,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1977,(R Z5790 u102 102),Z1977,Z1977⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6534,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z194,Z4128,Z7682,Z194⟩,⟨(R u24 Z1185 24),Z5206,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2109,Z5960,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6706,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),(R Z5375 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6106,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3250 127),Z6855,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,(R Z4792 u72 72),Z712,Z712⟩,⟨Z1735,(R (R Z5653 u96 96) u100 100),Z1735,Z1735⟩,⟨Z2494,Z6339,Z2494,Z2494⟩,⟨Z3545,Z7023,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7461,(R u65 Z30 65)⟩,⟨Z1006,Z5085,Z1006,Z1006⟩,⟨Z2019,(R Z5811 u102 102),Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6568,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,Z4208,Z7717,Z262⟩,⟨(R u24 Z1201 24),(R Z5273 u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2145,Z5999,Z2145,Z2145⟩,⟨Z3106,Z6738,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z529 15),(R Z4592 u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1471,Z5393,Z1471,Z1471⟩,⟨Z2340,Z6139,Z2340,Z2340⟩,⟨(R u63 Z3271 63),Z6894,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4827 u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R Z5713 u96 96) u100 100),Z1808,Z1808⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6428,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3616,Z7106,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7604,(R u65 Z68 65)⟩,⟨Z1063,(R Z5145 u96 96),Z1063,Z1063⟩,⟨Z2039,Z5844,Z2039,Z2039⟩,⟨(R Z2910 u88 88),Z6604,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4292,Z7753,(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1287 u81 81),(R Z5316 u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2173 108),Z6040,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6778,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4676,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u26 Z1511 26),(R Z5456 u96 96),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2366,Z6236,Z2366,Z2366⟩,⟨Z3326,Z6972,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4855 u72 72) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,(R Z5735 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2635 113),Z6464,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3654,Z7127,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u72 72),Z7649,(R u65 Z127 65)⟩,⟨(R u118 (R u82 Z1121 82) 118),Z5167,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2064,Z5890,Z2064,Z2064⟩,⟨Z2965,Z6643,Z2965,Z2965⟩⟩,⟨⟨Z366,Z4364,Z7799,Z366⟩,⟨Z1363,Z5350,Z1363,Z1363⟩,⟨(R Z2214 u44 44),Z6068,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z6828,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),(R Z5601 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6284,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,Z6997,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R Z4873 u72 72) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),(R Z5764 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6498,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3686,Z7157,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3739,Z7392,(R u1 Z8 1)⟩,⟨(R u24 Z976 24),Z5070,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1999,(R Z5796 u102 102),Z1999,Z1999⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6540,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4148 u96 96),Z7690,(R u65 Z221 65)⟩,⟨(R u24 Z1189 24),(R Z5213 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2125,Z5978,Z2125,Z2125⟩,⟨Z3068,Z6715,Z3068,Z3068⟩⟩,⟨⟨Z455,(R Z4528 u96 96),Z455,Z455⟩,⟨(R u26 Z1407 26),(R Z5379 u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2301,Z6118,Z2301,Z2301⟩,⟨(R u127 Z3254 127),Z6866,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R Z4797 u72 72),Z718,Z718⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5664 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2509 49),Z6404,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,Z7056,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7568,(R u1 Z36 1)⟩,⟨Z1016,(R Z5093 u102 102),Z1016,Z1016⟩,⟨Z2027,Z5819,Z2027,Z2027⟩,⟨Z2855,Z6576,Z2855,Z2855⟩⟩,⟨⟨Z269,Z4228,Z7734,Z269⟩,⟨(R u24 Z1205 24),(R Z5278 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2155,Z6007,Z2155,Z2155⟩,⟨(R u108 Z3111 108),Z6744,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4604 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,Z5404,Z1494,Z1494⟩,⟨Z2345,Z6144,Z2345,Z2345⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6900,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4835 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R (R Z5718 u96 96) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z6447,Z2594,Z2594⟩,⟨Z3632,Z7110,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7629,Z88⟩,⟨(R Z1075 u81 81),(R Z5152 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2043,Z5853,Z2043,Z2043⟩,⟨(R u49 Z2929 49),Z6615,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4308,Z7763,(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),Z5320,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2177 108),Z6051,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3163 127),Z6790,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4700,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1534,(R Z5460 u96 96),Z1534,Z1534⟩,⟨(R u126 Z2377 126),Z6250,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z6978,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4860 u72 72) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z5741 u96 96),Z1871,Z1871⟩,⟨Z2654,Z6470,Z2654,Z2654⟩,⟨Z3663,Z7131,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z139,(R Z4004 u72 72),Z7656,Z139⟩,⟨(R u24 Z1133 24),Z5175,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5911,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u126 Z2997 126),Z6659,(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z406,Z4440,Z7807,Z406⟩,⟨Z1369,Z5360,Z1369,Z1369⟩,⟨(R u108 Z2223 108),Z6076,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3232 63),Z6835,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,(R (R Z4773 u72 72) u96 96),Z686,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5615 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6298,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7002,Z3463,Z3463⟩⟩,⟨⟨Z917,(R Z4879 u72 72),Z917,Z917⟩,⟨Z1925,(R Z5770 u100 100),Z1925,Z1925⟩,⟨(R u49 Z2712 49),Z6504,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3691,Z7167,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,Z7434,(R u65 Z19 65)⟩,⟨(R u24 Z987 24),(R Z5077 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2004,(R Z5800 u102 102),Z2004,Z2004⟩,⟨(R u63 Z2820 63),Z6548,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,Z7698,(R u65 Z232 65)⟩,⟨(R u24 Z1193 24),Z5255,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2133,Z5986,Z2133,Z2133⟩,⟨Z3086,Z6721,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),(R Z4544 u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1429,(R Z5384 u102 102),Z1429,Z1429⟩,⟨Z2319,Z6126,Z2319,Z2319⟩,⟨(R u127 Z3258 127),Z6873,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,(R (R Z4803 u72 72) u100 100),Z722,Z722⟩,⟨Z1770,(R Z5677 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2520 49),Z6410,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3579,Z7065,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7581,(R u1 Z42 1)⟩,⟨Z1044,(R Z5128 u100 100),Z1044,Z1044⟩,⟨Z2031,Z5826,Z2031,Z2031⟩,⟨(R Z2880 u54 54),Z6588,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z273,Z4256,Z7740,Z273⟩,⟨Z1254,Z5285,Z1254,Z1254⟩,⟨(R u108 Z2164 108),Z6018,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3115,Z6767,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),Z4628,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5431,Z1499,Z1499⟩,⟨Z2350,Z6156,Z2350,Z2350⟩,⟨(R u127 Z3296 127),Z6929,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4840 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1819,(R (R Z5722 u96 96) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2610 49),Z6454,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,Z7115,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,Z7636,(R u1 Z92 1)⟩,⟨(R u24 Z1090 24),(R Z5157 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2047,Z5858,Z2047,Z2047⟩,⟨(R u113 Z2946 113),Z6620,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4332 u100 100),Z7770,(R u79 Z344 79)⟩,⟨(R u26 Z1301 26),Z5325,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2181,Z6056,Z2181,Z2181⟩,⟨(R u126 (R u118 Z3208 118) 126),Z6817,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4752 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5477 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u126 Z2384 126),Z6256,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4864 u72 72) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1892,(R Z5750 u96 96),Z1892,Z1892⟩,⟨Z2670,Z6483,Z2670,Z2670⟩,⟨Z3670,Z7138,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4016 u72 72) u102 102),Z7663,(R Z163 u12 12)⟩,⟨Z1171,Z5193,Z1171,Z1171⟩,⟨Z2084,Z5923,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z6671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4456,Z7827,(R u1 Z423 1)⟩,⟨Z1388,(R Z5366 u96 96),Z1388,Z1388⟩,⟨(R u108 Z2271 108),Z6087,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3237 63),Z6842,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,(R Z4781 u72 72),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5622 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2470,Z6308,Z2470,Z2470⟩,⟨Z3500,Z7010,Z3500,Z3500⟩⟩,⟨⟨Z949,(R Z4885 u72 72),Z949,Z949⟩,⟨Z1931,(R Z5776 u100 100),Z1931,Z1931⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6512,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3701,Z7331,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7444,(R u65 Z24 65)⟩,⟨(R u82 Z998 82),Z5081,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2010,(R Z5805 u102 102),Z2010,Z2010⟩,⟨(R u127 Z2837 127),Z6559,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4176,Z7711,(R u65 Z239 65)⟩,⟨(R u24 Z1197 24),(R Z5265 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2141,Z5991,Z2141,Z2141⟩,⟨(R Z3096 u44 44),Z6728,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4568 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1447,(R Z5388 u102 102),Z1447,Z1447⟩,⟨Z2329,Z6131,Z2329,Z2329⟩,⟨(R u127 Z3262 127),Z6886,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4807 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1787,Z1787⟩,⟨(R u113 Z2532 113),Z6416,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,Z7081,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3831,Z7594,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1052,(R (R Z5138 u96 96) u100 100),Z1052,Z1052⟩,⟨Z2035,Z5839,Z2035,Z2035⟩,⟨(R u118 Z2896 118),Z6599,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4276 u100 100),Z7747,(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5307,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2169,Z6031,Z2169,Z2169⟩,⟨Z3124,Z6772,Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4652,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1503,(R Z5443 u96 96),Z1503,Z1503⟩,⟨Z2357,Z6166,Z2357,Z2357⟩,⟨Z3319,Z6943,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4851 u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1825,(R Z5729 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2624 113),Z6459,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3645,Z7120,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7644,(R u65 Z116 65)⟩,⟨(R u118 Z1111 118),(R Z5161 u102 102),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2051,Z5874,Z2051,Z2051⟩,⟨(R u113 Z2955 113),Z6632,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4348,Z7783,(R u24 Z356 24)⟩,⟨(R u26 Z1311 26),Z5344,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨(R u126 Z3215 126),Z6822,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4758 u72 72) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5503,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2396 u102 102),Z6272,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3397,Z6992,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4869 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z5757 u100 100) u102 102),Z1897,Z1897⟩,⟨Z2682,Z6492,Z2682,Z2682⟩,⟨Z3680,Z7148,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4032 u72 72),Z7670,(R Z167 u12 12)⟩,⟨(R Z1180 u88 88),(R Z5199 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2104,Z5954,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6692,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4480 u102 102),Z7841,(R u65 Z437 65)⟩,⟨Z1393,(R Z5370 u96 96),Z1393,Z1393⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6092,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3244 63),Z6849,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4788 u72 72) u96 96),Z695,Z695⟩,⟨Z1712,Z5639,Z1712,Z1712⟩,⟨Z2478,Z6319,Z2478,Z2478⟩,⟨Z3519,Z7016,Z3519,Z3519⟩⟩,⟨⟨Z961,(R Z4891 u72 72),Z961,Z961⟩,⟨Z1939,(R Z5783 u100 100),Z1939,Z1939⟩,⟨(R u113 Z2739 113),Z6523,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z7355,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7382,(R u1 Z5 1)⟩,⟨(R Z969 u81 81),(R Z5063 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1978,(R Z5791 u102 102),Z1978,Z1978⟩,⟨(R u118 Z2783 118),Z6535,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4132,Z7686,(R u1 Z200 1)⟩,⟨(R u24 Z1186 24),Z5209,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2110,Z5968,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z6707,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4516 u96 96) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5376 u100 100),Z1401,Z1401⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6108,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3251 127),Z6856,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4793 u72 72),Z715,Z715⟩,⟨Z1736,(R (R Z5654 u96 96) u102 102),Z1736,Z1736⟩,⟨(R u108 Z2497 108),Z6347,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,Z7026,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,Z7468,(R u65 Z32 65)⟩,⟨(R u82 Z1010 82),Z5086,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2022,(R Z5812 u102 102),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6571,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z263,(R Z4216 u100 100),Z7722,Z263⟩,⟨(R u24 Z1202 24),(R Z5274 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2146,Z6000,Z2146,Z2146⟩,⟨(R u108 Z3107 108),Z6739,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4593 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5399,Z1478,Z1478⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨(R u63 Z3272 63),Z6895,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4828 u72 72) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R (R Z5714 u96 96) u100 100),Z1809,Z1809⟩,⟨(R u49 Z2543 49),Z6438,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3618,Z7107,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3861,Z7611,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1071 u81 81),(R (R Z5148 u100 100) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2040,Z5845,Z2040,Z2040⟩,⟨Z2912,Z6607,Z2912,Z2912⟩⟩,⟨⟨Z300,Z4296,Z7755,Z300⟩,⟨(R u26 Z1289 26),(R Z5317 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2174 108),Z6042,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6782,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4680,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u26 Z1512 26),(R Z5457 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2369 u62 62),Z6242,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3327,Z6973,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4856 u72 72) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1837,(R Z5736 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2636 113),Z6466,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3656,Z7128,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3992 u72 72),Z7651,(R u65 Z128 65)⟩,⟨(R u118 Z1122 118),Z5169,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5895,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u26 Z2981 26),Z6644,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4428 u96 96),Z7800,(R u24 Z369 24)⟩,⟨Z1364,(R Z5352 u96 96),Z1364,Z1364⟩,⟨(R u108 Z2217 108),Z6071,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3222 126),Z6829,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4768 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u24 Z1623 24),(R Z5605 u96 96),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6290,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,Z6998,Z3456,Z3456⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R Z4874 u72 72) u102 102),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R Z1920 u102 102),(R Z5765 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6499,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3688,Z7159,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,Z7396,(R u1 Z9 1)⟩,⟨(R u24 Z977 24),Z5073,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,(R Z5797 u102 102),Z2001,Z2001⟩,⟨Z2806,Z6543,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u100 100),Z7693,(R u65 Z225 65)⟩,⟨(R u24 Z1190 24),Z5215,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2128,Z5980,Z2128,Z2128⟩,⟨Z3071,Z6716,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4532 u96 96),Z459,Z459⟩,⟨(R u26 Z1409 26),(R Z5380 u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2302,Z6120,Z2302,Z2302⟩,⟨(R u127 Z3255 127),Z6868,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R Z4800 u72 72),Z719,Z719⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5665 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u49 Z2514 49),Z6406,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3574,Z7057,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7569,(R u1 Z37 1)⟩,⟨(R Z1021 u88 88),Z5099,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2028,Z5820,Z2028,Z2028⟩,⟨Z2859,Z6579,Z2859,Z2859⟩⟩,⟨⟨Z270,Z4232,Z7735,Z270⟩,⟨(R u24 Z1208 24),(R Z5280 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨Z3112,Z6745,Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4608 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,Z5408,Z1495,Z1495⟩,⟨Z2347,Z6147,Z2347,Z2347⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6917,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4836 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R Z5719 u96 96) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),Z6448,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3633,Z7111,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7631,(R u1 Z89 1)⟩,⟨Z1076,(R Z5153 u100 100),Z1076,Z1076⟩,⟨Z2044,Z5854,Z2044,Z2044⟩,⟨(R u49 Z2932 49),Z6616,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,Z7765,(R u79 Z340 79)⟩,⟨(R u26 Z1295 26),Z5321,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2178 108),Z6052,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3164 127),Z6808,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4712,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u126 Z1535 126),(R Z5461 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2378,Z6252,Z2378,Z2378⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4861 u72 72) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,(R Z5744 u96 96),Z1873,Z1873⟩,⟨Z2656,Z6479,Z2656,Z2656⟩,⟨Z3665,Z7133,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4005 u72 72) u96 96),Z7657,Z141⟩,⟨Z1155,Z5178,Z1155,Z1155⟩,⟨(R (R Z2081 u72 72) u100 100),Z5915,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u126 Z3003 126),Z6660,(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4444,Z7814,(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5363 u96 96) u100 100),Z1371,Z1371⟩,⟨(R u108 Z2224 108),Z6078,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3233 63),Z6836,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4774 u72 72) u100 100),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5618 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6300,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7005,Z3465,Z3465⟩⟩,⟨⟨Z940,(R Z4880 u72 72),Z940,Z940⟩,⟨Z1926,(R Z5771 u100 100),Z1926,Z1926⟩,⟨(R u49 Z2717 49),Z6506,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3696,Z7169,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,Z7435,(R u65 Z20 65)⟩,⟨(R u24 Z988 24),(R Z5078 u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2006,(R Z5802 u102 102),Z2006,Z2006⟩,⟨(R u63 Z2823 63),Z6555,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,Z7702,(R u65 Z233 65)⟩,⟨(R u24 Z1194 24),(R (R Z5258 u96 96) u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2134,Z5987,Z2134,Z2134⟩,⟨(R Z3092 u44 44),Z6722,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4548 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1430 76),(R Z5385 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2326,Z6127,Z2326,Z2326⟩,⟨(R u127 Z3259 127),Z6878,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,(R (R Z4804 u72 72) u102 102),Z723,Z723⟩,⟨Z1782,Z5689,Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6411,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7067,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7587,(R u1 Z44 1)⟩,⟨Z1046,(R Z5129 u102 102),Z1046,Z1046⟩,⟨Z2032,Z5828,Z2032,Z2032⟩,⟨(R u118 Z2886 118),Z6590,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z281,Z4264,Z7741,Z281⟩,⟨Z1274,Z5292,Z1274,Z1274⟩,⟨(R u108 Z2165 108),Z6027,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3116 108),Z6768,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4632,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5432 u96 96),Z1500,Z1500⟩,⟨Z2352,Z6158,Z2352,Z2352⟩,⟨(R u127 Z3298 127),Z6934,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4846 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,(R (R Z5723 u96 96) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z6455,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3641,Z7117,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7639,(R u1 Z103 1)⟩,⟨(R u82 Z1107 82),(R Z5158 u102 102),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2048,Z5860,Z2048,Z2048⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4336 u102 102),Z7776,(R u79 Z346 79)⟩,⟨(R u26 Z1304 26),(R Z5341 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2182,Z6058,Z2182,Z2182⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6818,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4753 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5478 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u126 Z2386 126),Z6260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4865 u72 72) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,(R (R Z5753 u100 100) u102 102),Z1893,Z1893⟩,⟨Z2671,Z6484,Z2671,Z2671⟩,⟨Z3671,Z7142,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,(R Z4020 u72 72),Z7666,Z164⟩,⟨(R Z1176 u88 88),Z5195,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2087,Z5931,Z2087,Z2087⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4460,Z7831,(R u1 Z424 1)⟩,⟨Z1389,(R Z5367 u96 96),Z1389,Z1389⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6088,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3238 63),Z6844,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4782 u72 72),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u44 44),Z6310,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3501,Z7012,Z3501,Z3501⟩⟩,⟨⟨Z950,(R Z4886 u72 72),Z950,Z950⟩,⟨Z1933,(R Z5777 u100 100),Z1933,Z1933⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6518,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3703,Z7340,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7446,(R u65 Z25 65)⟩,⟨(R u82 Z999 82),Z5082,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2013,(R Z5807 u102 102),Z2013,Z2013⟩,⟨(R u127 Z2840 127),Z6560,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z4180,Z7712,Z244⟩,⟨(R u24 Z1198 24),(R Z5266 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2142,Z5992,Z2142,Z2142⟩,⟨(R Z3097 u44 44),Z6732,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4572 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1452,Z5390,Z1452,Z1452⟩,⟨Z2330,Z6132,Z2330,Z2330⟩,⟨(R u127 Z3263 127),Z6889,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4809 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R (R Z5709 u96 96) u100 100),Z1788,Z1788⟩,⟨(R u113 Z2534 113),Z6419,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,Z7095,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7596,(R u65 Z65 65)⟩,⟨Z1053,(R (R Z5139 u96 96) u102 102),Z1053,Z1053⟩,⟨Z2036,Z5840,Z2036,Z2036⟩,⟨(R u118 Z2897 118),Z6600,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4280 u102 102),Z7748,(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5310,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2170,Z6032,Z2170,Z2170⟩,⟨(R u63 Z3138 63),Z6773,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4656,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1505 26),Z5451,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2359,Z6167,Z2359,Z2359⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4852 u72 72) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z5732 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6460,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,Z7121,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,Z7645,(R u65 Z117 65)⟩,⟨(R u118 Z1112 118),(R Z5162 u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2052,Z5879,Z2052,Z2052⟩,⟨(R u113 Z2956 113),Z6639,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4352,Z7791,(R u24 Z359 24)⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5346,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2204,Z6063,Z2204,Z2204⟩,⟨(R u126 (R u118 Z3217 118) 126),Z6823,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4759 u72 72) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5506,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,Z6278,Z2401,Z2401⟩,⟨Z3412,Z6993,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4870 u72 72) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5758 u100 100) u102 102),Z1911,Z1911⟩,⟨Z2691,Z6494,Z2691,Z2691⟩,⟨Z3682,Z7151,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4036 u72 72),Z7672,(R u76 Z175 76)⟩,⟨Z1181,Z5200,Z1181,Z1181⟩,⟨Z2105,Z5955,Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z6698,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4484,Z7850,(R u65 Z440 65)⟩,⟨Z1394,(R Z5371 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2280 108),Z6098,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3247 63),Z6850,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R (R Z4789 u72 72) u100 100),Z703,Z703⟩,⟨Z1723,Z5640,Z1723,Z1723⟩,⟨(R Z2479 u44 44),Z6320,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3524,Z7018,Z3524,Z3524⟩⟩,⟨⟨(R Z964 u81 81),(R Z4894 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1942,(R Z5784 u100 100),Z1942,Z1942⟩,⟨(R u113 Z2743 113),Z6524,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7356,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7385,(R u1 Z6 1)⟩,⟨Z970,Z5065,Z970,Z970⟩,⟨Z1983,(R Z5792 u102 102),Z1983,Z1983⟩,⟨(R u126 (R u118 Z2788 118) 126),Z6536,(R u126 (R u118 Z2788 118) 126),(R u126 (R u118 Z2788 118) 126)⟩⟩,⟨⟨(R u1 Z201 1),Z4140,Z7688,(R u1 Z201 1)⟩,⟨(R u24 Z1187 24),(R Z5211 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2121,Z5970,Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z6708,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4520 u96 96) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R Z5377 u100 100),Z1403,Z1403⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z6860,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R Z4795 u72 72),Z716,Z716⟩,⟨Z1737,(R Z5660 u96 96),Z1737,Z1737⟩,⟨(R u108 Z2498 108),Z6348,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3551,Z7031,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3765,Z7473,(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1011 82),Z5090,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2024,(R Z5814 u102 102),Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z267,Z4224,Z7727,Z267⟩,⟨(R u24 Z1203 24),(R Z5275 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2153,Z6003,Z2153,Z2153⟩,⟨Z3108,Z6741,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4596 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1481,Z5400,Z1481,Z1481⟩,⟨Z2343,Z6142,Z2343,Z2343⟩,⟨(R u63 Z3273 63),Z6897,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4829 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R (R Z5715 u96 96) u100 100),Z1810,Z1810⟩,⟨(R u49 Z2544 49),Z6439,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3619,Z7108,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,Z7615,(R u65 Z70 65)⟩,⟨(R Z1072 u81 81),(R Z5149 u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2041,Z5847,Z2041,Z2041⟩,⟨(R u49 Z2920 49),Z6608,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4300,Z7756,(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R Z5318 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2175 108),Z6043,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6783,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4684,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1514,(R Z5458 u96 96),Z1514,Z1514⟩,⟨Z2370,Z6244,Z2370,Z2370⟩,⟨Z3351,Z6974,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4857 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1840 u44 44),(R Z5739 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2645,Z6467,Z2645,Z2645⟩,⟨Z3660,Z7129,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3997 u72 72),Z7653,(R u65 Z129 65)⟩,⟨Z1129,Z5173,Z1129,Z1129⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5903,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R Z2986 u62 62),Z6650,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4432 u100 100),Z7802,(R u24 Z372 24)⟩,⟨Z1366,(R Z5353 u100 100),Z1366,Z1366⟩,⟨(R u108 Z2218 108),Z6072,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z6830,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4769 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u24 Z1624 24),(R Z5610 u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6291,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7000,Z3458,Z3458⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z4876 u72 72),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1922 u102 102),(R Z5768 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2699 u100 100) u114 114),Z6500,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3689,Z7160,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3742,Z7422,(R u1 Z12 1)⟩,⟨Z978,Z5075,Z978,Z978⟩,⟨Z2002,(R Z5798 u102 102),Z2002,Z2002⟩,⟨(R u63 Z2814 63),Z6544,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u102 102),Z7694,(R u65 Z226 65)⟩,⟨(R u24 Z1191 24),Z5219,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2130,Z5982,Z2130,Z2130⟩,⟨Z3073,Z6719,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z478 26),(R Z4536 u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1412,(R Z5382 u102 102),Z1412,Z1412⟩,⟨Z2303,Z6122,Z2303,Z2303⟩,⟨(R u127 Z3256 127),Z6870,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,(R Z4801 u72 72),Z720,Z720⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5669 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2515 49),Z6407,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,Z7058,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7571,(R u1 Z39 1)⟩,⟨Z1023,(R Z5118 u102 102),Z1023,Z1023⟩,⟨Z2029,Z5821,Z2029,Z2029⟩,⟨(R u24 Z2866 24),Z6580,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z271,Z4236,Z7737,Z271⟩,⟨Z1235,(R Z5281 u102 102),Z1235,Z1235⟩,⟨(R Z2157 u44 44),Z6015,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3113 108),Z6747,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4612 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,Z5412,Z1496,Z1496⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6922,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4838 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R (R Z5720 u96 96) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z6450,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,Z7112,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7633,(R u1 Z90 1)⟩,⟨(R u24 Z1078 24),(R Z5154 u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨(R u113 Z2940 113),Z6618,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4324,Z7767,(R u79 Z341 79)⟩,⟨(R u26 Z1298 26),Z5323,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2179,Z6054,Z2179,Z2179⟩,⟨(R u127 Z3165 127),Z6809,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨(R u126 Z1536 126),(R Z5462 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z6254,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4862 u72 72) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1874,(R Z5747 u96 96),Z1874,Z1874⟩,⟨Z2664,Z6480,Z2664,Z2664⟩,⟨Z3666,Z7134,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4008 u72 72) u96 96),Z7659,Z160⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5918,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6663,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z4448,Z7820,(R u1 Z415 1)⟩,⟨Z1376,(R (R Z5364 u96 96) u102 102),Z1376,Z1376⟩,⟨Z2241,Z6079,Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6839,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R (R Z4775 u72 72) u102 102),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5620 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨Z3467,Z7006,Z3467,Z3467⟩⟩,⟨⟨Z941,(R Z4883 u72 72),Z941,Z941⟩,⟨Z1928,(R Z5774 u100 100),Z1928,Z1928⟩,⟨(R u49 Z2719 49),Z6507,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,Z7171,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7437,(R u65 Z21 65)⟩,⟨(R u24 Z989 24),(R Z5079 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2007,(R Z5803 u102 102),Z2007,Z2007⟩,⟨(R u63 Z2826 63),Z6556,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4169,Z7705,(R u65 Z237 65)⟩,⟨(R u24 Z1195 24),(R (R Z5259 u96 96) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2135,Z5988,Z2135,Z2135⟩,⟨(R Z3094 u44 44),Z6724,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4556 u100 100) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1440 76),(R Z5386 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨(R u127 Z3260 127),Z6880,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4805 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z5690,Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7588,(R u65 Z62 65)⟩,⟨Z1048,Z5133,Z1048,Z1048⟩,⟨Z2033,Z5832,Z2033,Z2033⟩,⟨(R u118 Z2888 118),Z6591,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z290,Z4268,Z7742,Z290⟩,⟨Z1277,Z5295,Z1277,Z1277⟩,⟨(R u108 Z2166 108),Z6028,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3117 108),Z6769,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1501 26),Z5437,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2353,Z6159,Z2353,Z2353⟩,⟨Z3317,Z6936,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z5725 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2622 113),Z6456,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3642,Z7118,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7642,(R u1 Z104 1)⟩,⟨(R u82 Z1108 82),(R Z5159 u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2049,Z5863,Z2049,Z2049⟩,⟨(R u113 Z2952 113),Z6628,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z349 u72 72),Z4340,Z7779,(R Z349 u72 72)⟩,⟨(R u26 Z1307 26),(R Z5342 u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2187,Z6059,Z2187,Z2187⟩,⟨(R u126 (R u118 Z3212 118) 126),Z6819,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4756 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5491,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2390 126),Z6264,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,Z6989,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4866 u72 72) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1894,(R (R Z5754 u100 100) u102 102),Z1894,Z1894⟩,⟨Z2678,Z6490,Z2678,Z2678⟩,⟨Z3672,Z7144,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4024 u72 72),Z7667,(R Z165 u12 12)⟩,⟨(R Z1177 u88 88),Z5196,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2095,Z5939,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6690,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),Z7837,(R u1 Z426 1)⟩,⟨Z1390,(R Z5368 u96 96),Z1390,Z1390⟩,⟨(R u108 Z2274 108),Z6090,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3239 63),Z6845,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z693,(R Z4784 u72 72),Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5635,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u44 44),Z6311,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3505,Z7013,Z3505,Z3505⟩⟩,⟨⟨Z951,(R Z4889 u72 72),Z951,Z951⟩,⟨Z1935,(R Z5779 u100 100),Z1935,Z1935⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6519,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3710,Z7350,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7450,(R u65 Z27 65)⟩,⟨(R u82 Z1000 82),Z5083,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2015,(R Z5808 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6566,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z4192,Z7714,Z247⟩,⟨(R u24 Z1199 24),(R (R Z5268 u100 100) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2143,Z5994,Z2143,Z2143⟩,⟨(R u108 Z3100 108),Z6736,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z512,(R Z4576 u100 100),Z512,Z512⟩,⟨Z1468,Z5391,Z1468,Z1468⟩,⟨Z2338,Z6135,Z2338,Z2338⟩,⟨(R u63 Z3269 63),Z6890,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4810 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1789,(R (R Z5710 u96 96) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2535 113),Z6420,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3613,Z7096,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7598,(R u65 Z66 65)⟩,⟨Z1057,(R Z5141 u96 96),Z1057,Z1057⟩,⟨Z2037,Z5841,Z2037,Z2037⟩,⟨(R u118 Z2899 118),Z6602,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4284,Z7750,(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5314,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨(R u63 Z3140 63),Z6775,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4660,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1506 26),(R (R Z5454 u96 96) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2361,Z6168,Z2361,Z2361⟩,⟨Z3324,Z6970,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4853 u72 72) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1830,(R Z5733 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2633 113),Z6462,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,Z7124,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u72 72),Z7646,(R u65 Z118 65)⟩,⟨(R u82 Z1119 82),(R Z5163 u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2054,Z5882,Z2054,Z2054⟩,⟨(R u113 Z2958 113),Z6640,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,Z4356,Z7795,Z364⟩,⟨Z1341,Z5347,Z1341,Z1341⟩,⟨(R Z2210 u44 44),Z6064,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u118 Z3218 118) 126),Z6825,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4761 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5598 u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6279,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,Z6994,Z3420,Z3420⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4871 u72 72) u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1912,(R Z5761 u100 100),Z1912,Z1912⟩,⟨(R (R Z2694 u100 100) u114 114),Z6495,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3683,Z7154,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4040 u72 72),Z7675,(R u76 Z181 76)⟩,⟨(R u24 Z1183 24),Z5204,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2107,Z5956,Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z6699,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4496,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),(R (R Z5373 u100 100) u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6099,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u127 Z3248 127),Z6852,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R (R Z4790 u72 72) u102 102),Z704,Z704⟩,⟨Z1733,Z5643,Z1733,Z1733⟩,⟨(R u108 Z2491 108),Z6336,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3525,Z7019,Z3525,Z3525⟩⟩,⟨⟨(R Z965 u81 81),(R Z4898 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1948 u54 54),(R Z5786 u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2744 113),Z6531,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3721,Z7359,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30229 ok30229)
