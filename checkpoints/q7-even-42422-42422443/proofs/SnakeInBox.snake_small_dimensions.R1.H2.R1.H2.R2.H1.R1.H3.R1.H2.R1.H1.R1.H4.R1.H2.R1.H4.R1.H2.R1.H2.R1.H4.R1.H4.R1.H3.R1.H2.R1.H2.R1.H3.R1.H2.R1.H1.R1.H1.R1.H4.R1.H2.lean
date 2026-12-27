import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s33726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1044950569250865188) (lf 57349)) (node (lf 57728185999397) (lf 113255335444504) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 981902374564741206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 990902975072010314) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 107215269134360) (lf 972875381952888880) (lf 5033271307)) (node (lf 7583834161) (lf 1008892084881096732) (lf 7583834161) (lf 7583834161)) (node (lf 9076798002144061571270) (lf 1004421473555382284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 765686706665242632) (lf 16577880247) (lf 16577880247))) (node (node (lf 10000416900) (lf 1080959579020197934) (lf 8707773031077955321912) (lf 10000416900)) (node (lf 106115288719529) (lf 1134999473396580392) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 118753631862820) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 81369229459476) (lf 2105591) (lf 2105591))) (node (node (lf 1319055) (lf 1135024766928781398) (lf 1319055) (lf 1319055)) (node (lf 12027664488512300269574) (lf 8855301948771138011194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 134148203995184) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 765703198936973348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3539297) (lf 972868784883105830) (lf 1335443)) (node (lf 127555698237576) (lf 1008926169741606936) (lf 127555698237576) (lf 127555698237576)) (node (lf 50033618231379) (lf 630578720997998600) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 1004421478253002834) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155205) (lf 878301993364799516) (lf 972885277557686320) (lf 1155205)) (node (lf 7852204083) (lf 7084333443002902364200) (lf 7852204083) (lf 7852204083)) (node (lf 12691900407449987498068) (lf 860280997248581652) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056315) (lf 666609713886167052) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846089) (lf 1080971125167358006) (lf 8707809066472044118084) (lf 48932092846089)) (node (lf 12550758555) (lf 864786794020339758) (lf 12550758555) (lf 12550758555)) (node (lf 1153045214564909216) (lf 1004400584578973734) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 9002776801278559600660) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830169) (lf 756690501989793816) (lf 6509830169) (lf 6509830169)) (node (lf 15638143173) (lf 1080969471202066496) (lf 15638143173) (lf 15638143173)) (node (lf 13282196226605860028456) (lf 1099000916571226162) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408183) (lf 882798990016725028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 8560235097389424853030) (lf 13221601413)) (node (lf 2885984269) (lf 8855193845887406506012) (lf 2885984269) (lf 2885984269)) (node (lf 51133264076883) (lf 1004423672310235144) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443662547) (lf 1044956066809110620) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970460827784) (lf 878301994170105896) (lf 129749620490288) (lf 87970460827784)) (node (lf 93696104730989123407855654) (lf 837761897721184296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1098955282677268492) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 9003074068540780544074) (lf 12550627467)) (node (lf 516143) (lf 8265123225404600696878) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 860285396771553322) (lf 1892515) (lf 1892515)) (node (lf 1157563658807279808) (lf 801722102901522452) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1368103) (lf 981877083783626776) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1008919572671791182) (lf 14698537163) (lf 14698537163)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 118753161773092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 1098971775351783466) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 9297978754052024352796) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 1004396184787566604) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 9002677715489687502856) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 878301994572759086) (lf 8707691962986127622194) (lf 14161207443)) (node (lf 3825655833) (lf 981877083783987240) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 122607492284452) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050845) (lf 7969822179145682452492) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506572181645) (lf 119857706909780) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 927841584434233398) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 107758515421232) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 7748542319452104507412) (lf 3326229) (lf 3326229))) (node (node (lf 8486322024707295297670) (lf 864791188308672536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 1008923970718318676) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091621) (lf 972886377539240006) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244363) (lf 972878680487821348) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3359067) (lf 1098997064119549988) (lf 155655)) (node (lf 57727649128457) (lf 113257751363608) (lf 57727649128457) (lf 57727649128457)) (node (lf 1071978770998051014) (lf 9298167937122211463254) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 1062960569982378058) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 117658683621400) (lf 882806686598234160) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 8043744272225569259548) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 909801896485978120) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691192343) (lf 1135002774548742190) (lf 8117540271112959230008) (lf 3691192343)) (node (lf 105565532897448) (lf 819750797746552878) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555800657) (lf 122610311200804) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056439) (lf 1044916484390027284) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 1080983770423492698) (lf 1269903) (lf 1269903)) (node (lf 15503843527) (lf 1080966172667183162) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 882803389875388466) (lf 16577781959) (lf 16577781959)) (node (lf 3440941) (lf 882796790993436708) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1098969576328527910) (lf 1409359877)) (node (lf 7181033515) (lf 123153356161048) (lf 7181033515) (lf 7181033515)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 1044957723190165586) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171595) (lf 85767544397852) (lf 108857020432432) (lf 1171595)) (node (lf 3825508373) (lf 8264925063722461151272) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 747674506507878412) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210760) (lf 107214866645050) (lf 8707854102468317904964) (lf 84628054252200188107210760)) (node (lf 16980123835) (lf 8855364992568851546158) (lf 16980123835) (lf 16980123835)) (node (lf 843843) (lf 1004413778718703654) (lf 843843) (lf 843843)) (node (lf 8658034801) (lf 891794094777827348) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813469) (lf 927827290380009496) (lf 15100813469) (lf 15100813469)) (node (lf 127557845958852) (lf 8265105220901695832128) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175145189) (lf 1004418177973239864) (lf 16175145189) (lf 16175145189)) (node (lf 3359035) (lf 972870983906312228) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 8707908129171172032550) (lf 4764803079)) (node (lf 7315267621) (lf 7084333436405832597532) (lf 7315267621) (lf 7315267621)) (node (lf 51132995625029) (lf 1062924286098661384) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738565256) (lf 92369916166184) (lf 1098993765584617520) (lf 10738565256)) (node (lf 135802102669491) (lf 7896071247040891846696) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1062930883168428052) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619436) (lf 6789167508031340363788) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 113260637093966) (lf 1098997064119550032) (lf 1286173)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004411579963850794) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7231952420594004721684) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 1134999473395925016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 8265105228598277226574) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 1004423676336767044) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 134148203610148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 7305793452179133595690) (lf 9740061028098481635332)) (node (lf 855780147877691534) (lf 8043645193033766928412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 1004400582834143244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16913441010) (lf 801715503818375176) (lf 16913441010) (lf 16913441010))) (node (node (lf 7748434236364146507923) (lf 927837191689322542) (lf 1098976173398556722) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1134999473396285480) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 122608700391460) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 1062926485121794060) (lf 16980484317) (lf 16980484317))) (node (node (lf 270363) (lf 123151745450051) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1008906378532257846) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 12818448432) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 1062930883168305172) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 1080963973643681816) (lf 22542605918217) (lf 22542605918217)) (node (lf 129755929673868) (lf 1008926169741606996) (lf 129755929673868) (lf 129755929673868)) (node (lf 1135039063399416036) (lf 1044943972181205062) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244369) (lf 945863679390810148) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1099005860212703268) (lf 1204357)) (node (lf 128105521160359) (lf 123151745450008) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 1099000918181838922) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 131952334995480) (lf 945857082320945200) (lf 11476885643)) (node (lf 133603213598867) (lf 9298140883638609985564) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603545) (lf 1098983321835044876) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528305946681) (lf 1062924286098276360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 927841589735833654) (lf 8707908139066776682552) (lf 12282159251)) (node (lf 67623924949035) (lf 8264979110216524578862) (lf 67623924949035) (lf 67623924949035)) (node (lf 106389051217826615441096736) (lf 129755190755364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 1080987068958376032) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 927847081992372288) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 122607492530226) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 972868784883023908) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 8707691956389057855526) (lf 4630618117)) (node (lf 837765199679471754) (lf 138546787581976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953375891) (lf 891817738707189768) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 1099000918718709842) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 981891931620196380) (lf 1098987168514752560) (lf 11745222795)) (node (lf 1387139474911428628) (lf 7084369471799921393704) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 51133398212635) (lf 882786897200971796) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 882782497342259212) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 107214866939962) (lf 9002920943954426413126) (lf 6107144219)) (node (lf 16913006778) (lf 1008901980485746734) (lf 16913006778) (lf 16913006778)) (node (lf 1892581) (lf 1004423674323501094) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 972858889278455828) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 85769960259608) (lf 303139) (lf 303139)) (node (lf 127557845942408) (lf 8855419045659984740416) (lf 127557845942408) (lf 127557845942408)) (node (lf 1080992019110461608) (lf 1044936275599810616) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506491) (lf 1098971775351734308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 882798990016774186) (lf 10134560903)) (node (lf 1351139264657915916) (lf 8855220867485170778140) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 46734814781461) (lf 666609717040283660) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 1099005865245966440) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 1008898686447255592) (lf 1098997064119550000) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 864783495485456424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 91263693275172) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 8707628891700623392780) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127537679366701088780) (lf 981897981551394894) (lf 9002984000946279481426) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 9298239972726016966702) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 7305793440084505690132) (lf 3326211) (lf 3326211))) (node (node (lf 100616656707719) (lf 927837185984806936) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832722117) (lf 8265123242996786741326) (lf 14832722117) (lf 14832722117)) (node (lf 1941613) (lf 1062957271447494724) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 97861903990820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3539327) (lf 8560262121186212380714) (lf 1122439)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 891789698409218060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1044909887320260616) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 95663149309998) (lf 9003056040948131495986) (lf 46731190542357)) (node (lf 8120705081) (lf 8265123222106065813544) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 111063492804644) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 8707908114877520871436) (lf 1056863) (lf 1056863))) (node (node (lf 221199) (lf 10939727956) (lf 221199) (lf 221199)) (node (lf 1459212463387459588) (lf 8855401025763917086774) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1099008067021611204) (lf 122609640030256) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128487) (lf 1080966172666970136) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1080987063388209236) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 1098986069003108388) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 801731996492890150) (lf 1204359)) (node (lf 127555698237606) (lf 981902372551442456) (lf 127555698237606) (lf 127555698237606)) (node (lf 184725470322766) (lf 1135039055815180400) (lf 184725470322766) (lf 184725470322766)) (node (lf 111225898279995991999184976) (lf 127558314950736) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206980094170578948) (lf 756694358065217564) (lf 1062950674377408560) (lf 1206980094170578948)) (node (lf 1089973376418857106) (lf 1080949680529866780) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769429) (lf 81370236092436) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950812216) (lf 1062924286098538504) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 9002920942854914785348) (lf 14429905047)) (node (lf 11585104751532957843482) (lf 7896071250339426730030) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564942040) (lf 134155384815652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1958079) (lf 765693303735009300) (lf 1958079) (lf 1958079))) (node (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 13356277897) (lf 8855365002464456196160) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044900) (lf 1044940128856637490) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391797) (lf 1098969576328445988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 7600815248872875294748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 909801897895477256) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255332403) (lf 1044957723592818776) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 107212853674012) (lf 1098989367538040880) (lf 13892968591)) (node (lf 1499191) (lf 7600896320263237877800) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 972854491231846412) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 963877535526600768) (lf 8117513259410799607882) (lf 12550643867)) (node (lf 16913006748) (lf 8265105211006091182126) (lf 16913006748) (lf 16913006748)) (node (lf 1876131) (lf 1062972118746890278) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 1098959680723877908) (lf 17249050817) (lf 17249050817))) (node (node (lf 1368227) (lf 864783491727163416) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 1080969471739166784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255266859) (lf 891820484734795844) (lf 8255266859) (lf 8255266859)) (node (lf 3408193) (lf 108856349163556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 972870983906361386) (lf 13355835527)) (node (lf 25841409253391) (lf 819740899725983772) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076821) (lf 122604942032908) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679253) (lf 1099008066416705644) (lf 7852679253) (lf 7852679253))) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 1062977062656868400) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8855364989270316662824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 4228251684) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 972854491231944716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875768844) (lf 113262784872526) (lf 8707908156658962727000) (lf 10478164982626875768844)) (node (lf 17248559289) (lf 8043645207327418089526) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 1098983323848310826) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8117450179329202356244) (lf 3293449) (lf 3293449))) (node (node (lf 6715398561535624495238) (lf 1008901980485435416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722061) (lf 8855446074954330406990) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314408036) (lf 909835982755938374) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293511) (lf 882806686598234148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520453) (lf 95668450738200) (lf 8707908131370195288106) (lf 11342520453)) (node (lf 62125695688745) (lf 8265069172313467502620) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415315) (lf 122604942393356) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 6789149491433807593480) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980732527781374738436) (lf 981880387217866798) (lf 8560172056890246201400) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 1008898683561574440) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 14965932068) (lf 778331) (lf 778331)) (node (lf 974959) (lf 801722100888141844) (lf 974959) (lf 974959))) (node (node (lf 516111) (lf 1008923975214694486) (lf 516111) (lf 516111)) (node (lf 1876165) (lf 1008906380142968886) (lf 1876165) (lf 1876165)) (node (lf 7047274535) (lf 127550328922160) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9003001981259928535060) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061861) (lf 981890277923356696) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028331806791) (lf 1135039055815114836) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287)) (node (lf 3424597) (lf 127550328799268) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 990910671452045348) (lf 90117)) (node (lf 57727112224777) (lf 963883575726948376) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 9298140915524447191126) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004423676739420234) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 113262784528408) (lf 1044932977064558640) (lf 2885902347)) (node (lf 62126769446953) (lf 1080949679992766492) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 990868890211549196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 8707628889501600137224) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 1044936275599687736) (lf 85771907383428)) (node (lf 105565532897448) (lf 7084369475098456277038) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827031) (lf 122610042732580) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 945837291111481364) (lf 2105583) (lf 2105583))) (node (node (lf 1564833) (lf 1008926174237950042) (lf 1564833) (lf 1564833)) (node (lf 12027736546106338197510) (lf 864793391090106426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 860288695843356722) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 91262686642212) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3162467) (lf 990883183661023270) (lf 1597587)) (node (lf 1400875) (lf 1080983764853276696) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 1004379691844468744) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303419347177) (lf 990907373118521426) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286285) (lf 878304192388087836) (lf 990899676335603760) (lf 1286285)) (node (lf 3422855189) (lf 7600842277067709333544) (lf 3422855189) (lf 3422855189)) (node (lf 15101272279) (lf 765693306889125908) (lf 15101272279) (lf 15101272279)) (node (lf 8389615731) (lf 666609716033650700) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054144109948558278664) (lf 1135014320695902262) (lf 9002956971651933814852) (lf 84628054144109948558278664)) (node (lf 16845856939) (lf 9298023799943902789678) (lf 16845856939) (lf 16845856939)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 801722100888240148) (lf 8658067569) (lf 8658067569))) (node (node (lf 6510092321) (lf 783712100156669976) (lf 6510092321) (lf 6510092321)) (node (lf 14564237449) (lf 105561170018368) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 1004410481391730744) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 909820588183601188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 9002956955159259398182) (lf 13221666949)) (node (lf 7315218469) (lf 756690507358601244) (lf 7315218469) (lf 7315218469)) (node (lf 48933972369477) (lf 1044909887320743944) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1044957723861254236) (lf 16443662515) (lf 16443662515))) (node (node (lf 9530605704) (lf 864783498371137576) (lf 134148203872304) (lf 9530605704)) (node (lf 93696104730989123407855638) (lf 9297996775047603634216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1044916484390510612) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 8560036924712169029644) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 1098993765584617552) (lf 14698111115)) (node (lf 1581247) (lf 8855419035764380090414) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 860288695306485802) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7969795161945964691476) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 1008898681950502936) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 113257751412814) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 972885278027612228) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 120952453464100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506557) (lf 8707664936990316838954) (lf 1122313)) (node (lf 131403384971431) (lf 837755298235498524) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 105012756086796) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 747672307484622856) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 9002893911361545863218) (lf 12013756563)) (node (lf 8120639543) (lf 1008898681950863400) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 105015708942372) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 8707691942095406694412) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345237) (lf 119859854393428) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 8265069186607118663734) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 108858027065392) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 9002920916466635718676) (lf 3375385) (lf 3375385))) (node (node (lf 1384489) (lf 100061195714584) (lf 1384489) (lf 1384489)) (node (lf 15906611341) (lf 1080981565829988436) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 1004421477447696454) (lf 16175177957) (lf 16175177957)) (node (lf 3359055) (lf 1044936275599491108) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 1044956066809085988) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1135020364117164056) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 1080981566367072342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856913489) (lf 1062972121162809418) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 117660831105048) (lf 891813885987192880) (lf 11476770955)) (node (lf 102816619585683) (lf 8265105201110486532124) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 1044957718492545036) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 74772159791112) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 8560262128882793775160) (lf 5838675991)) (node (lf 12886417576) (lf 9297978763947629002798) (lf 12886417576) (lf 12886417576)) (node (lf 70925010280529) (lf 127550328660004) (lf 70925010280529) (lf 70925010280529)) (node (lf 2056431) (lf 1062930883167944724) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 119859854639194) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 8855446063959214129210) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 909818389160312868) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 9002812839971183280166) (lf 2483101701)) (node (lf 102816082649227) (lf 1135030259721961496) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 860280996443275272) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 1062964968028889170) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171591) (lf 85767544659996) (lf 972886377069330480) (lf 1171591)) (node (lf 7852204069) (lf 8855220874082240544808) (lf 7852204069) (lf 7852204069)) (node (lf 67626206978131) (lf 1004400583371014164) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 765688905285795852) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107194376) (lf 963877535123947578) (lf 9003002007648207601732) (lf 84628054252200188107194376)) (node (lf 16980074653) (lf 927837188803641390) (lf 16980074653) (lf 16980074653)) (node (lf 843811) (lf 122606687223846) (lf 843811) (lf 843811)) (node (lf 8658034785) (lf 909808493555744788) (lf 8658034785) (lf 8658034785))) (node (node (lf 1581217) (lf 85767544340504) (lf 1581217) (lf 1581217)) (node (lf 118760544960648) (lf 8855401031261475225664) (lf 118760544960648) (lf 118760544960648)) (node (lf 132506789388457) (lf 1004421476508172344) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391803) (lf 990885382684229668) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 9003056034351061729318) (lf 2617434119)) (node (lf 7315267597) (lf 783712102706954268) (lf 7315267597) (lf 7315267597)) (node (lf 64327672045651) (lf 1098983321566609416) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 1062977068226936936) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 107213658685480) (lf 990910671452045360) (lf 1204243)) (node (lf 101717107859607) (lf 8043645199630836695080) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1062972117538930708) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 765688907835981836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 113255335444547) (lf 1098999263142838352) (lf 15944730714125)) (node (lf 1581121) (lf 1008901982096457774) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 972870984376451114) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7305739396888977145876) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 819750793317302296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8855401038958056620110) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1044942878508122180) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 828760191729549348) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188972293469052934) (lf 3408255) (lf 8707746001783609655338) (lf 1188972293469052934)) (node (lf 1071961176664260774) (lf 8265006121918684200988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1004403881369075724) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 828737101985251336) (lf 16443654372) (lf 16443654372))) (node (node (lf 1220629) (lf 927848737299611694) (lf 8707836078174203740210) (lf 1220629)) (node (lf 66524279136281) (lf 8265105207707556298792) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 108864469516324) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 8560262104693537964044) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 123158389325908) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 1080963973643927606) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 6375997488) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 1098959680724140052) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241189) (lf 100063611633688) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137682572) (lf 1080983764853276756) (lf 129757137682572) (lf 129757137682572)) (node (lf 1957999) (lf 1044957722384859206) (lf 1957999) (lf 1957999)) (node (lf 3260753) (lf 990899676335603748) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1099008059235991588) (lf 1335429)) (node (lf 128104447402121) (lf 131948912214040) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 1080987063925211232) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 122609640030288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624500363) (lf 131954482479128) (lf 972878680487821360) (lf 13624500363)) (node (lf 837769598262853778) (lf 8855446047466539712540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 1098955282677751820) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 9002812823478508863496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 927848737836482614) (lf 8117459212916736180292) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 837765196256067630) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 106390194929471084095537184) (lf 129749620613156) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 7748380189865518874644) (lf 2023647) (lf 2023647))) (node (node (lf 1826959) (lf 123156242038880) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 7896134310629814681664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1004418177570586674) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 990883183660941348) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 7748515307749944885286) (lf 2483200005)) (node (lf 1053944579064422562) (lf 6420223628153316507676) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092909203) (lf 891787499385962504) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 990910671653404760) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 1008913529384468508) (lf 972888576092618800) (lf 13892706443)) (node (lf 1387172460663029796) (lf 8855256902879259574312) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 104576584825608357357961242) (lf 1004410478975811604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 909804095509135372) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 1098987168514834502) (lf 6107389979)) (node (lf 138551351525532) (lf 1080959575597416494) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925349) (lf 1044926379995160614) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 990873288056373268) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 783718697226534936) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1062972119954849848) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 97859890708516) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 891806189405732906) (lf 11208302727)) (node (lf 1351139265060569100) (lf 783712105122873372) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 64327135158293) (lf 1004384090159480844) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 1099005860212703327) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 1008913530189774888) (lf 1044956066809086000) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 9298023796645367906344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 105014500835364) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 9002776796880513089548) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164982626875818004) (lf 1008919577168183374) (lf 9003002015344788996178) (lf 10478164982626875818004)) (node (lf 11806492703664705503264) (lf 1135002771931463726) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852597349) (lf 1044940128319766570) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 882786896194338836) (lf 3178761) (lf 3178761))) (node (node (lf 127005875314855) (lf 95663149137944) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463941) (lf 8855419053356566134862) (lf 15906463941) (lf 15906463941)) (node (lf 7584194667) (lf 1098986074036666436) (lf 7584194667) (lf 7584194667)) (node (lf 3211591) (lf 972875381952888868) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342520455) (lf 107212852920344) (lf 8707836073776157229098) (lf 11342520455)) (node (lf 3288719401) (lf 927827290783072284) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215052822) (lf 1004411577950584844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 1062924286098178056) (lf 8121147507) (lf 8121147507))) (node (node (lf 46730922074117) (lf 107214061338670) (lf 9003074055346641010738) (lf 46730922074117)) (node (lf 3825541145) (lf 8855419032465845207080) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520860) (lf 111057050353700) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 747678904554389524) (lf 1007735) (lf 1007735))) (node (node (lf 778267) (lf 13087211604) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 8265123229802647207990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892455) (lf 118753631862832) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8117540251321749930004) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174537) (lf 927847081589604376) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 123153356161108) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 1098987168514752548) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 828753594659766310) (lf 1597575)) (node (lf 127554691580040) (lf 1008923970718318616) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271053890756686) (lf 14965792816) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184944) (lf 129757338239056) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10537246859) (lf 878294296783290396) (lf 1098979471933243440) (lf 10537246859)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332377) (lf 122605478903828) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643491687329514818043960) (lf 8560280116893024223240) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 1098986069003206724) (lf 31337759285257)) (node (lf 12550824107) (lf 8043645202929371578414) (lf 12550824107) (lf 12550824107)) (node (lf 1013431976714764448) (lf 1004396186532397094) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1827007) (lf 6567806583544469602324) (lf 1827007) (lf 1827007))) (node (node (lf 4362346525) (lf 131954482544752) (lf 4362346525) (lf 4362346525)) (node (lf 15638143175) (lf 927847084408291392) (lf 15638143175) (lf 15638143175)) (node (lf 13282160193960349040680) (lf 1044957721042681906) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424565) (lf 93461709930532) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 8560199068592405823526) (lf 10000343173)) (node (lf 3288686629) (lf 756690504942682140) (lf 3288686629) (lf 3288686629)) (node (lf 1089988771729391762) (lf 105012487913480) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 1062968266563772504) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722761) (lf 1135014318951071772) (lf 115454224498736) (lf 9597722761)) (node (lf 31339772796967) (lf 837761895305265192) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 122605479264276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 990868890009763852) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 981891934036115520) (lf 9002956974950468698186) (lf 14698127515)) (node (lf 532543) (lf 8855401021365870575662) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1098983323579875366) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 6789203541226405904404) (lf 17248952545) (lf 17248952545))) (node (node (lf 1400995) (lf 927833887449874456) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181262891) (lf 1004411581708681284) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 111055640854564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 990885382684278826) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 8264961085922410414108) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610181) (lf 860278797688422412) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 666607514057605128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 92369916461096) (lf 1099005860212703280) (lf 12013707411)) (node (lf 1515577) (lf 927833890268758056) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 12818186276) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050869) (lf 1044912086343614476) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537361549) (lf 1135020368882270286) (lf 9003074076237361938520) (lf 10537361549)) (node (lf 1153027620231119008) (lf 8265006136212335362102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 105015306240048) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 9002893894868871446548) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707362447522) (lf 1080959575597105176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906463885) (lf 1008919574282502222) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091627) (lf 1004413780866187334) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 891813885987192868) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384585) (lf 107214061027352) (lf 9003074050948594499626) (lf 1384585)) (node (lf 62126769446959) (lf 927827293198991388) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 945832893937762316) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 747672310303211528) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771907383428) (lf 981891932828155950) (lf 8707746009480191049784) (lf 85771907383428)) (node (lf 66524816023593) (lf 9298167911833444024360) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 115461539381284) (lf 778327) (lf 778327)) (node (lf 974943) (lf 828743699055018004) (lf 974943) (lf 974943))) (node (node (lf 86441664369572614215221262) (lf 1008923977362178134) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 9298167919530025418806) (lf 1613957) (lf 1613957)) (node (lf 6912794663) (lf 129755190755376) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8707908119275567382548) (lf 3522847) (lf 3522847))) (node (node (lf 26940786647049) (lf 1008911876090232856) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523106831) (lf 138546787582036) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 129749620490276) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 1044953867785797668) (lf 286725)) (node (lf 31339370061833) (lf 981897974504865816) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 8855446079352376918102) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 1044946171204460618) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 10939432984) (lf 1062947375842476080) (lf 5033517067)) (node (lf 1466419) (lf 85769960718364) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1004423672578670604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 801715503818473480) (lf 16577781943) (lf 16577781943))) (node (node (lf 10470203524) (lf 95668451344430) (lf 1062950674377605176) (lf 10470203524)) (node (lf 12886417590) (lf 819750795330633774) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 120959097602084) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 972858889278357524) (lf 2105567) (lf 2105567))) (node (node (lf 1826977) (lf 1008926176385433690) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 981886979388637242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1004403883919212594) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 801731996492808228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 1044926379994775590) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1135026961187029016) (lf 3959808043) (lf 3959808043)) (node (lf 63228026216531) (lf 105012487553032) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 1004423677276291154) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 878307490923020316) (lf 1062957271447273520) (lf 1171471)) (node (lf 7852154917) (lf 783718699776720936) (lf 7852154917) (lf 7852154917)) (node (lf 15034163414) (lf 105013292957716) (lf 15034163414) (lf 15034163414)) (node (lf 8389615723) (lf 8559955859918876213260) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107210772) (lf 878307492936286266) (lf 8707836088069808390212) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 927837186387722286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1004410480183771174) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 828743699055116308) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319069) (lf 819740897712504856) (lf 1319069) (lf 1319069)) (node (lf 15637979273) (lf 1135012667535818816) (lf 15637979273) (lf 15637979273)) (node (lf 132506789404841) (lf 1004411580903374904) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 93463857414180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8560262118987189125158) (lf 1105927)) (node (lf 7315218445) (lf 9297915703657241051164) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610195) (lf 1044957718224109576) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 1062970465587028060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10738581644) (lf 878307491728326696) (lf 972892974139195440) (lf 10738581644)) (node (lf 93696104730989123407757334) (lf 7600923341861002149928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 1044957719029415956) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 8707610877302113878028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 107215269593152) (lf 1044953867785797712) (lf 14698373275)) (node (lf 1564859) (lf 981880384332185646) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 882810541734133802) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8560090972305744085012) (lf 3187075) (lf 3187075))) (node (node (lf 30239321546759) (lf 1080956277062172696) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893197963) (lf 1135020364117213262) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 1004421477313478724) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 127550328537124) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 7969822195638356869162) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 7600923335263932383260) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 122604942131212) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754148) (lf 765686706262540296) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161240211) (lf 864786796906020910) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 35737953558553) (lf 1080956277062533160) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 107764957872164) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 8707745985290935238668) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345229) (lf 123151745450019) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 9298086854736732602422) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 122608834625584) (lf 15906709733) (lf 15906709733)) (node (lf 3408153) (lf 945837291111841812) (lf 3408153) (lf 3408153))) (node (node (lf 26940786663461) (lf 981884780365135896) (lf 26940786663461) (lf 26940786663461)) (node (lf 129757137682628) (lf 117655797940308) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 990900776048754758) (lf 16980517101) (lf 16980517101)) (node (lf 3178833) (lf 1062950674377408548) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1098999263142838308) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 117653516222488) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1071978770998050958) (lf 8855446081551400173658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856913457) (lf 1098989367538040895) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 119859854393368) (lf 909828284765110320) (lf 13624254603)) (node (lf 133603213631667) (lf 8265123215508996046876) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348821) (lf 1062954524816015372) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077785) (lf 990866690986606600) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691175955) (lf 878304194132918326) (lf 8707836081472738623544) (lf 3691175955)) (node (lf 1531963) (lf 7084387489496965791790) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 127556167467044) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056415) (lf 1098959680723779604) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 1008908579166224442) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1004411580500721714) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 91264834125860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 7969822193439333613606) (lf 4630585349)) (node (lf 129205167055019) (lf 131949449314328) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 74771018940424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 1062972121699680338) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1433743) (lf 107212853379100) (lf 990900775847247920) (lf 1433743)) (node (lf 7852204053) (lf 783718702192640040) (lf 7852204053) (lf 7852204053)) (node (lf 51133398278171) (lf 860288693830090772) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 76969035464716) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 981891933633462330) (lf 8707908145663846449220) (lf 1269787)) (node (lf 16980123805) (lf 963865983540953134) (lf 16980123805) (lf 16980123805)) (node (lf 942187) (lf 1004418176765280294) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 81369229557780) (lf 8658034753) (lf 8658034753))) (node (node (lf 1843361) (lf 1008892084880637976) (lf 1843361) (lf 1843361)) (node (lf 127556637982856) (lf 963875881427320896) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638241449) (lf 1004423675531460664) (lf 15638241449) (lf 15638241449)) (node (lf 3440955) (lf 1044928579017981988) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 801734195516145706) (lf 4765048839)) (node (lf 7315169293) (lf 8043564128240474112028) (lf 7315169293) (lf 7315169293)) (node (lf 51132995624981) (lf 1098953083654496264) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 963862690173468712) (lf 1044953867785797680) (lf 3422724115)) (node (lf 135802102669479) (lf 8265006128515753967656) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 1098983322371915796) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 7969759128750899150860) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 113262784577614) (lf 1099008059235991632) (lf 51129237020685)) (node (lf 11806208975238511067168) (lf 9298167915131978907694) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8929278100447367282850) (lf 1004421475568648234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 7969822183543728963604) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 837765192095219736) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768011) (lf 963883578008715342) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 1044942872669577284) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 882803388063301668) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972293469052932) (lf 3441023) (lf 972870983906623530) (lf 1188972293469052932)) (node (lf 1071961176664260750) (lf 8855301932278463594524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 882782499154460684) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908754148) (lf 74772159692808) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 46730922074131) (lf 95663149137955) (lf 9002983983354093436978) (lf 46730922074131)) (node (lf 4362543145) (lf 8855401018067335692328) (lf 4362543145) (lf 4362543145)) (node (lf 15101304989) (lf 108858027065380) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 8707836057283482812428) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 131952334995540) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 100063611879478) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 14965932080) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 7969939277134040809492) (lf 3391773) (lf 3391773))) (node (node (lf 31339370061863) (lf 102260219002904) (lf 31339370061863) (lf 31339370061863)) (node (lf 1062970471896088716) (lf 119854821228628) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211023) (lf 1062958370959122502) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 1044942872669356068) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 765703199339659302) (lf 1597573)) (node (lf 128105521160329) (lf 8053751832) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513271053890756686) (lf 9298240000213807661152) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153425) (lf 122610042732624) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7453250302387237781643) (lf 13087211544) (lf 990893079265738800) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 1008892086491807772) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348761) (lf 1099000914021089292) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 8560117987306438590472) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 107214598209590) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 7600923345159537033262) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 106390194929471084095471648) (lf 134153237332004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 7969741118750436147220) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 123158389522528) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564253893) (lf 8043708263219759530048) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642341) (lf 1004421476105519154) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326259) (lf 1044926379994693668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 7969876236634862157862) (lf 4630683653)) (node (lf 1053937981793255562) (lf 6862945485923151052828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361344659) (lf 1004411577682149384) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896947) (lf 1004423677678944344) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 990902974870536240) (lf 11745222791)) (node (lf 1387172460663029780) (lf 819747499211669544) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 76971182948364) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 927848738507571264) (lf 9002956972751445442630) (lf 10537361555)) (node (lf 138551351525532) (lf 95665565368366) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990885) (lf 1044957720237375526) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 1044916484390125588) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 819747494782369816) (lf 352291) (lf 352291)) (node (lf 58829979639883) (lf 1008911877701107776) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 1098983324787834936) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 101158828245028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 909820588183650346) (lf 13355786375)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 105012755988492) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 1099005867393450088) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 1062970465587003440) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 927833887852838952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 122606686879780) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599021) (lf 828739301008605196) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875817996) (lf 1008919579315667022) (lf 9003074072938827055186) (lf 10478164982626875817996)) (node (lf 96718788228421268019740704) (lf 7600923349557583544374) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 1044957720505810986) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 963865983540641816) (lf 100617059360903) (lf 100617059360903)) (node (lf 13624713357) (lf 981897976518230094) (lf 13624713357) (lf 13624713357)) (node (lf 7584194661) (lf 1098986069003329604) (lf 7584194661) (lf 7584194661)) (node (lf 3227975) (lf 1044932977064558628) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342520453) (lf 92369915805720) (lf 9002983978956046925866) (lf 11342520453)) (node (lf 4362477615) (lf 7896134290838605381660) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038389123694614) (lf 909804096918732812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 1098953083654012936) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704458261) (lf 963865988708352046) (lf 7748515317645549535288) (lf 5704458261)) (node (lf 8120639529) (lf 981877085797302312) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 122609103093796) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 765693303332306964) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 138551552344148) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 8855419040162426601526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 122610042732592) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 8707836061681529323540) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999399) (lf 105558753935384) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806795) (lf 1135030259721961556) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 1044946171204288548) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 891803990382477350) (lf 1204363)) (node (lf 1044936279962468488) (lf 1080981565829988376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184725470445649) (lf 127558314950719) (lf 184725470445649) (lf 184725470445649)) (node (lf 111225898279995991998988336) (lf 134155384815696) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1155211) (lf 783715955829489692) (lf 107757508788272) (lf 1155211)) (node (lf 3825623077) (lf 1134992876326813724) (lf 3825623077) (lf 3825623077)) (node (lf 66526426865689) (lf 860278798225293332) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445145505848) (lf 8707908112678497615880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945329673) (lf 1008913531129298998) (lf 7969939303522319876164) (lf 48929945329673)) (node (lf 12550824091) (lf 8265006131814288850990) (lf 12550824091) (lf 12550824091)) (node (lf 9445746397716005191840) (lf 122606686961702) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445859000902036996286) (lf 7969759133148945661972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 1135039060579942512) (lf 6509830173) (lf 6509830173)) (node (lf 14564253833) (lf 981890277923520576) (lf 14564253833) (lf 14564253833)) (node (lf 13282196222757368004648) (lf 1062954527366152242) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506485) (lf 801734195516096548) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1044926379995037734) (lf 13221568645)) (node (lf 3288686605) (lf 7895963154052764991516) (lf 3288686605) (lf 3288686605)) (node (lf 1089990970752647314) (lf 972852292678778888) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 1062972122102333528) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805682313) (lf 783718705078321192) (lf 118753162035248) (lf 10805682313)) (node (lf 30239992635415) (lf 8264979106917989695528) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 972858889748545556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1044912086343516172) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 9002983996548232970314) (lf 12550627475)) (node (lf 516155) (lf 963865985822670894) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1099000915765919782) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 7231925398996240449556) (lf 17248952513) (lf 17248952513))) (node (node (lf 1466531) (lf 92364614205464) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 963883575726997582) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040960235) (lf 909834883244310596) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 5369102372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 1044928579018031146) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 8855256896282189807644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972254741) (lf 1004393985764278284) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 6567707497755597504520) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 107213658980392) (lf 1099008059235991600) (lf 14161191059)) (node (lf 4362543159) (lf 9298086847040151207976) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441811996) (lf 6375735332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653533) (lf 1062926485121531916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813389) (lf 117658683621460) (lf 9003074078436385194076) (lf 10805813389)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 105015708942384) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 7748524305053594992660) (lf 3326221) (lf 3326221))) (node (node (lf 8486285992611741450374) (lf 95665565057048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611397) (lf 9298167932724164952142) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 122608834707526) (lf 16175177963) (lf 16175177963)) (node (lf 3162443) (lf 101160438923300) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 107214597963800) (lf 828760191729549360) (lf 1138699)) (node (lf 4362477609) (lf 963856087936303132) (lf 4362477609) (lf 4362477609)) (node (lf 135804116164807) (lf 1004418175020449804) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 8117315064743311228936) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 1008901984982138926) (lf 9002893914660080746552) (lf 85771907383428)) (node (lf 66524816023577) (lf 1080956277599633448) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 115455096930340) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319067) (lf 1080981571400237142) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1080963974181027894) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 129749620613168) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128485) (lf 1080969471201902616) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 134148203872292) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 1062968266563715108) (lf 548869)) (node (lf 57728186064937) (lf 1008919572671741976) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532684431) (lf 1008923972329013334) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1044957722653294666) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 13086916632) (lf 1098976173398310960) (lf 9597722763)) (node (lf 3959873587) (lf 1134992876326518812) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1044940126306500620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 828737101985349640) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 107214061633582) (lf 9002956965054864048184) (lf 1237015)) (node (lf 12416630952) (lf 8264961095818015064110) (lf 12416630952) (lf 12416630952)) (node (lf 1843297) (lf 120952655151140) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 990873288056274964) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 1080983768276009050) (lf 1269911) (lf 1269911)) (node (lf 14430101703) (lf 1008908577555513402) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 828753594659684388) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1062940778772693030) (lf 1089541)) (node (lf 3154468875) (lf 1080987063388209176) (lf 3154468875) (lf 3154468875)) (node (lf 63227757748243) (lf 74773166325768) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837160) (lf 1044950569250971730) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 927848736091652124) (lf 1098986069003108400) (lf 5301985295)) (node (lf 7852154901) (lf 7895990182247599030312) (lf 7852154901) (lf 7852154901)) (node (lf 1794139) (lf 122605479002132) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252196339615170568) (lf 927848738104918074) (lf 9002983993249698086980) (lf 84628054252196339615170568)) (node (lf 12953542813) (lf 8265069182209072152622) (lf 12953542813) (lf 12953542813)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 882786895388868628) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329821) (lf 864776894657298456) (lf 12953329821) (lf 12953329821)) (node (lf 15638143113) (lf 8043744292016778559552) (lf 15638143113) (lf 15638143113)) (node (lf 15638257833) (lf 122607895183416) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 945849385739436068) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 8560280133385698639910) (lf 2617319431)) (node (lf 3288637453) (lf 6715398554930970476572) (lf 3288637453) (lf 3288637453)) (node (lf 48933972369429) (lf 1062954524547579912) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 1062972122370768988) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738581640) (lf 927833893154439208) (lf 990907372917112880) (lf 10738581640)) (node (lf 101717107957927) (lf 864783493069537320) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1062954525352886292) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 765688905688498188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 1062968266563715152) (lf 8043618171440365453450)) (node (lf 1564855) (lf 9298140893534214635566) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 891817740988891178) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 8707664924895688933396) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 92367030124568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772377291) (lf 8043744299713359953998) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 990899676537126980) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 129749620228132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188972292462395396) (lf 3359103) (lf 8707691958588081111082) (lf 1188972292462395396)) (node (lf 131403384938639) (lf 864776895999770652) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 860285394758287372) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908754148) (lf 74770012209160) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161436819) (lf 878307492130979886) (lf 1062947375842721842) (lf 14161436819)) (node (lf 66524816023607) (lf 92367030485032) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 107758515421220) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 972854491232206860) (lf 16980549853) (lf 16980549853))) (node (node (lf 8117288054694580748428) (lf 123156241842260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 981884780365381686) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 111057050353712) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 1044916484390387732) (lf 3424537) (lf 3424537))) (node (node (lf 31338833174565) (lf 1008906378532012056) (lf 31338833174565) (lf 31338833174565)) (node (lf 120959836651660) (lf 1135024762163740756) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980484325) (lf 1004423676470984774) (lf 16980484325) (lf 16980484325)) (node (lf 3211601) (lf 1098979471933243428) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3244381) (lf 1062977062656868388) (lf 1138821)) (node (lf 101716168335497) (lf 119852807913496) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 1008926171352268890) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 1098989367538212938) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 123158389325848) (lf 101160438923312) (lf 11476787339)) (node (lf 133602945163411) (lf 8855419025868775440412) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882133) (lf 1062926485121916940) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 1044909887320358920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 9002983986652628320312) (lf 5838921751)) (node (lf 32439015923739) (lf 837765193840148526) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537232) (lf 127558314950692) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056383) (lf 747678905225494548) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 1080987066810892384) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 1080966173204283450) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 1004413779524010034) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 945847186716147748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8560118003799113007142) (lf 2483134469)) (node (lf 129205167022219) (lf 1135039055815114776) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 860288693024784392) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 1098993765584617535) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1695887) (lf 963877533110681628) (lf 1062958370958917680) (lf 1695887)) (node (lf 7852040213) (lf 9297942731852075089960) (lf 7852040213) (lf 7852040213)) (node (lf 67626206978123) (lf 882810540257738772) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 828739301008506892) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1008913531397734458) (lf 9003074065242245660740) (lf 3959660571)) (node (lf 12886425756) (lf 981880382318870574) (lf 12886425756) (lf 12886425756)) (node (lf 106994141370981130044981282) (lf 1004421475300212774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 945837291111579668) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 1080949679992307736) (lf 15101075617) (lf 15101075617)) (node (lf 127557845958792) (lf 8265123235300205346880) (lf 127557845958792) (lf 127557845958792)) (node (lf 16175145129) (lf 1044940129259290680) (lf 16175145129) (lf 16175145129)) (node (lf 3473723) (lf 1062942977795899428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3473785) (lf 828755793683021866) (lf 9597689991)) (node (lf 1351106279309082636) (lf 8264925057125391384604) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 64327135158341) (lf 860268902083624972) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 1062977070374420584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 981891932425502760) (lf 1062968266563715120) (lf 5570207763)) (node (lf 100617327796375) (lf 8855301938875533361192) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824900700) (lf 8560054939110678544396) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10477894764999764770828) (lf 963883583041880142) (lf 8707836095766389784658) (lf 10477894764999764770828)) (node (lf 11806492703664705568816) (lf 1080959576134516782) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 990885382885965866) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 864786790262095896) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9298122896727891165262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1044957722250641476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 891810587452260388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 1062942977796210730) (lf 11342520455)) (node (lf 1071961176664227982) (lf 864776898415689756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254355) (lf 1004410478438940684) (lf 65426915254355) (lf 65426915254355)) (node (lf 16913440996) (lf 990866690986508296) (lf 16913440996) (lf 16913440996))) (node (node (lf 1946361877) (lf 95668451049518) (lf 8707908135768241799218) (lf 1946361877)) (node (lf 4362543129) (lf 963862687287787560) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 122608834625572) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 9002983962463372509196) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 131954482479188) (lf 221207) (lf 221207)) (node (lf 1459221260487139394) (lf 1135007169977679926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 115455096930352) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 8117513229723985657876) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663433) (lf 1008908577555300376) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137633420) (lf 1135026961187029076) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584210991) (lf 1062972120894373958) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 1062957271447273508) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 8707628905994274553894) (lf 1138823)) (node (lf 101166412513416) (lf 138546787287064) (lf 101166412513416) (lf 101166412513416)) (node (lf 184724396580942) (lf 1135030259722158176) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129454063665) (lf 122610311200848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 138551552344088) (lf 1044936275599491120) (lf 1155085)) (node (lf 1089971177395601554) (lf 9298167905236374257692) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 105013292859412) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943288) (lf 1044909887320621064) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 8117477227315245695044) (lf 14429642887)) (node (lf 11585104751532957909018) (lf 864786791604420654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106390194929471083827036192) (lf 134148203995172) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958111) (lf 9002758786880050085908) (lf 1958111) (lf 1958111))) (node (node (lf 1318945) (lf 1135030262339436640) (lf 1318945) (lf 1318945)) (node (lf 15637995717) (lf 8265069192104676802624) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642281) (lf 1004423675128807474) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 1062940778772611108) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 8560172046994641551398) (lf 4630814725)) (node (lf 1053944578863022218) (lf 7084306414808068325404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970954113218) (lf 909832137216704520) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332435) (lf 1044953867785855064) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 1062960569982206000) (lf 13892706439)) (node (lf 1387172460662915092) (lf 7084387486198430908456) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 945832893064970252) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 107215269298240) (lf 1098989367538090058) (lf 10537361547)) (node (lf 16912957596) (lf 1135002771931168814) (lf 16912957596) (lf 16912957596)) (node (lf 1876163) (lf 1062954526560845862) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 1062930883168043028) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 837761893560287256) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 9298167925027583557696) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 1099000916973879352) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 107756703318052) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 93463857463338) (lf 11208351879)) (node (lf 26941189349415) (lf 7084369465202851627036) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672078421) (lf 76972189581324) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 1099008059235991647) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10134659219) (lf 1080956277062393896) (lf 1098999263142838320) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8043708250025619996712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 105014769303588) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 76971183046668) (lf 16980599005) (lf 16980599005))) (node (node (lf 10478164980977407000588) (lf 1080977173353726030) (lf 8707854113463434182744) (lf 10478164980977407000588)) (node (lf 12953526433) (lf 864791189650931766) (lf 12953526433) (lf 12953526433)) (node (lf 7047258149) (lf 1062954526829281322) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 7969876226739257507860) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 981880382318559256) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611403) (lf 9298140911126400680014) (lf 15906611403) (lf 15906611403)) (node (lf 8389533805) (lf 1099000917779185732) (lf 8389533805) (lf 8389533805)) (node (lf 3260743) (lf 1062947375842476068) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122437) (lf 107213658325016) (lf 9003001993354556440618) (lf 1122437)) (node (lf 7583703087) (lf 8043708243428550230044) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748167) (lf 1004413776973873164) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 747672308155727880) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704491029) (lf 963877534318641198) (lf 7969876246530466807864) (lf 5704491029)) (node (lf 8120639513) (lf 8855446054063609479208) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 12818448420) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 81367081975828) (lf 1007711) (lf 1007711))) (node (node (lf 778263) (lf 981902379597906006) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 8855446061760190873654) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 122610311200816) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 9002983966861419020308) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 963875879145439256) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139599) (lf 131949449314388) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194319) (lf 122609103142986) (lf 16175194319) (lf 16175194319)) (node (lf 3375445) (lf 118753162035236) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 91264834207782) (lf 1597579)) (node (lf 1044936279962468488) (lf 117655797940248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 127556167467103) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 972892974609006674) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246853) (lf 878297595318222876) (lf 945863679390810160) (lf 10537246853)) (node (lf 3825623061) (lf 6862972514117985091624) (lf 3825623061) (lf 3825623061)) (node (lf 66526963769369) (lf 1004393986301149204) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955257345633878072) (lf 666609713080860684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 1080963977066709046) (lf 8117513256112264724548) (lf 48932092846101)) (node (lf 16845856947) (lf 8855301942174068244526) (lf 16845856947) (lf 16845856947)) (node (lf 1153045214564941984) (lf 860285396503117862) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 8707628896098669903892) (lf 2105473) (lf 2105473))) (node (node (lf 4362346521) (lf 138551552344184) (lf 4362346521) (lf 4362346521)) (node (lf 15637995657) (lf 1008911876090396736) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044840) (lf 1098983324385181746) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 828755793682972708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 1062940778772955174) (lf 10000375941)) (node (lf 7315267627) (lf 8264898035527627112476) (lf 7315267627) (lf 7315267627)) (node (lf 8929206034056095482002) (lf 990866691188293640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1099000919121363032) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970460827784) (lf 819747502097350696) (lf 120952453726256) (lf 87970460827784)) (node (lf 65424633258023) (lf 8855274917277769089064) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1004421474092253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1062926485121433612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 9003002010946742485066) (lf 14698111123)) (node (lf 516151) (lf 9298122879135705120814) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 105014769352746) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 7305712375291212873748) (lf 17248821441) (lf 17248821441))) (node (node (lf 335909) (lf 963862685005709336) (lf 335909) (lf 335909)) (node (lf 99740291233317385788735498) (lf 981897974504915022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 115454224236580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 1062942977795948586) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 819740902141902876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610133) (lf 860280996711710732) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 6789068426640514777096) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 7969822200036403380274) (lf 12013723795)) (node (lf 3825655849) (lf 963862685006069800) (lf 3825655849) (lf 3825655849)) (node (lf 15101305051) (lf 105015306240036) (lf 15101305051) (lf 15101305051)) (node (lf 17249050861) (lf 1098955282677366796) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537312397) (lf 117660831105108) (lf 9003074085033454960744) (lf 10537312397)) (node (lf 581699) (lf 864791192066850870) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 9002902902068126203924) (lf 3227925) (lf 3227925))) (node (node (lf 8486322021408760414342) (lf 1135002771930857496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832672909) (lf 981902372551442516) (lf 14832672909) (lf 14832672909)) (node (lf 16980484331) (lf 1004418178912763974) (lf 16980484331) (lf 16980484331)) (node (lf 3195211) (lf 945857082320945188) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885787659) (lf 107214866432024) (lf 97861903990832) (lf 2885787659)) (node (lf 7583703081) (lf 981870486714220572) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 972854491702034444) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 8560036922513145774088) (lf 16577880279) (lf 16577880279))) (node (node (lf 10470203538) (lf 1008913530592428078) (lf 8707755016679445807160) (lf 10470203538)) (node (lf 66524279021593) (lf 9298239969427482083368) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 122609640030244) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 891794094777729044) (lf 2105595) (lf 2105595))) (node (node (lf 1319063) (lf 117660831383638) (lf 1319063) (lf 1319063)) (node (lf 12027736550504854511682) (lf 9298239977124063477814) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 134153237332016) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 9003074038853966594068) (lf 3211559) (lf 3211559))) (node (node (lf 31338833158153) (lf 105561169854488) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 8855419057754612645974) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1004421477716131914) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 990907372917112868) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fc28d451989fe146228fc4ff0a3d40ce1b39032a45f0dac9175225837648928d5c5032355471e0de91c6a35f0d1c8d7462f837218ba936c5f90c5949ae051920aa4d3031c933c05703b94996092926390321d9e426876684db07640ef858704d9447605682688eef1ddc0bd4f178a7a199a3c1c84d0f05200640f88008f4721343d14f139e263c5a81ac5db0bc21532133c71d04ce0652819c05f0b1a0e4a7b6c0b5016200921bac35d06e93d5e27b87330a253c5678a844508be116c7aa4f159e2a114c2278f569e2b3db4233911c88770dac21d4f119e2240d42338f149e23117c22d8f109e27498c78984672065498e229844f1e2149862698feaa4bf0d2405691a0a4bb114c88f52598e5613ec7f484211012202c434885d102a1ff492c920ea4b704bc27d8fe908422024405886910ba1dac3fe815324b305ac23852578e561264269924f033a48f641081530ee71f0c3b94feb834648f27f4c1330d5610842594f039e063fa477e844d1fd5145e27b8516a4ab127424c848f1435494e2fa85f30a991a5627b872b241e1a54928c81910972134425524f89ee0674269851285d30ba492789b905ce26d2927c2fd05d62ac2174c2ff05d20bec4f0524da49a21dc17e88c4a49b0bfc17d8880a4972e845d58421176149262c185b0a48f3d6c8938447224549167bc912b08a2454a921c7010e121baa21dc64d0875410e2818683071a121a81cc503230648c434184869e2f3c5c8218451207149066678e3108a2375a91fd0a71e721144864443b81ce10ea46ec8dd128a0be444a523d89ee1ccc28991d522f948ee1b485cd0a9945a650f91690842301a91cc0dd087948de9169230a46b111c2288d03074633a2919c50309fe1292918c05303bd48be2808503086d48b62c585870e3948ae1b580dd08753c0e9158f0308923c1a915c46308a23ffa8e5c735239548a61b5843a8eb320bc4098758a16342c485c83f32185445688a911907e6446a913c1b90b06076a912c5cd012608da911c7210cba1b2a137c34904dd48860d980470395487e2aa859ca43b18042fe854c86e30d741b845218e7614821adc73f06b5486e2aa8374a4331c8c36547cd90261f3290bc56b242b1b9433352138dce19a23b0c7b50ec1460e2c69182a42303dc0a9520f8932144a906c73f0a3d482e05680c4a4131c941a9c33b03460d4a903c72706a148161ae855b06e5480e1b385050a060e4a900c1ad23c91e4e39f9200819321543c940c381920604061520189fe06bc29051ff815e03028fed1fd0ac2157489751fd9fde15647f851fb81ce10fa161c33f058547e6016837300ca47de3aa87c6a3a30cec8e851f5805a0dca8f9c36700b202e41c951d986ce14148ec8d2aa3e300948c4828f05a947be281918b004a04d40ca478b90d21e2a8f6c183032203028f5c11d1dee07a478751e9902e1db642e876ca33f127c8cf46ad8d5e1ab42a651e78356479605680c6a3c73ef480f81e91d1507760dc81dca30706e48c151e186860d6a8efc5670b6147761b381ab018e01640578392a3b704c425a42798bde09e430f519b8a0a02e48cd440d86ce09bc20691d980be0e4a8ebc4f70346474428a91d58f7e207640f881ca3a706ac06351d183460d528e7c03f01ae00928e6c6ab02660c5a8e5c5f30e3947260d7835aa38f19340738296a38b02b40d580bea38718f433551c18af601341c2475590ae1d528d8c5f90c55443e06d91bea1bf3f848d8910f0a7214d415782a51e9a437c06d8299063641941208ee1237f00fc0af80faa37b1fec4348762a3771d143e251b9817a02ec06b51b780a2013c05e91b5864206528d9c7c9106b211441a51b19fc215ac8868249212546be343811905a91f763ee88550f890dde2af803508ce0dda8d6c6230c421c728d5c687023212128d4c19d02f6144c3ba88691029469e085867702521a748d2c769103e21428d1c18102fe09bc38882d6a34317e4137519f867e042433c82c50d3a1e7c4348846820b1ac425e40ff820a004407f519d89fe1482317c58304220b2c02d81de8c53035c07d40d98c521c0c31740d781b2035c0ca519b8c0610328ccc34904d945ce0de9172a32f462c0ca51958a0a10323ecc8130fb11f4642a87dc8e8b1d143e85193800a00042bc81c69f4716dc2da8fa28feb1f4c3ef474d8e9a1fd28c8c007000220ae2bb83828e931d2441547d38e921f4a3bfc8570efd09a61a482688efb21543be518f8af216728c6c0dd0205462e08981170049462608a81110049461e358813b0979461631585650c59460e02f81dea30314041e0840c82f305e40b886a906321b348bfc7a910d221628bec33b06a519be06d82968cd319bc29a866885bf0b7c17882dd05da2ad216fd17d16be0b7c568517d85c60bd455849eb93d645f417b82e313c145f64f58b5f05c227fa4f5c2f105ba0bbc4f54ec79da23b1c126905e9da30924123823b1da145ee7568fc7048a3e6a8bcd0071f82092c75c5177a0263f241258ec0943f126c24c848d143d45d630b8613222145ce06d8643052d45c61638304a2df06e429e828d03c145b606d80250a920a62877d16d210a185c877516d8c26183c841516b80ae016c0ca5169a2d212642478bfca2d3303c2468c00a2cf00fc081516586ba11741b851638a96152403cc07300f200928b0c1a306a1) (ReplayFast.packedGroup 6 0x46241835333870e0ea2998c0f102a14cbe8be8155265b1dc43df532b8b22018c1d6532983aa0a2c01251ef8136027c8f75327826a04dc0125325827a065241cc8390c394c8e28b9263a4c604aa990c56f0cd54c7e33f871c8c8f191c38e531d8be2097298dc81d0a2d4c66393917ca62f13543928514a62b04bc3548318a6271cec28f53118b8608ca765c2471d954c3e39d925aa61b1c9c984530b8e7a18b2984d17d0d9a4c1e42187b8a60b089418c530381464b52277c73709dd4c0628b926302514bfe14092e18e624b8297ec73709d64a2a97dc26904de17f411b52f980c6031a97bc5e525b14ace275873725654bd61a8928702514bce8c482d6a5e31af426052ef8b5e18b2976c07b23cd4bae0788124a5d33ad4765823b1dad4b9635b92e4a5cf02ac06352e5827a0a4419252e3a38e0c92970d29f1082187296fc76f0ece049296ec8090ed54b6e0a284be8eef1db43bb52d98b5e036296bc3cf07d11dce3b98864a5ab01ec06152d3815e031a968cecd049a41ca967c10703294b3639e91fb07c646c2965c05303b94b261219014a58f17ac31552c5873e031a939d2730a294b0e35886870e394b062c181dca57f042c09444ef835213bc28f52bd89d6147a95dc189018112d635384b4a5730e7406352b78f6a218a95ac3c1097d4ace0d7851ea563028c0d2929aa55f0f048cd52ad815e4aae05180c482f31aa4366817910b21e2c12e525b8352496a954c1450d7a12fa953c38708154a960788152a5470e1c2078711090d4a860ce8514a53f066c94ec73122f94a6e05780c4a53302b48cc52978e6645f294ad1e902a949fe056927ea5271ccc8be91d50a294a4641d861ea51f04bc0aa528d8d6212fa420c7c110814a2e0d6851ea5131db43b252878ed21efa942c1310d4e108425952838a2a4a0640e883ea4ff17e48cc527d8c06466212fc5f104bd49ee2c19230a4f31d343e552778d4e12ca93ac84310cd49ce36692719086205a937c1f71f890d6e1a1835aa4d7028c0b3525b89da147a92cc82310291de63a8881480a3013c02881948e9f1d3c3bc524d8aca16c2923c17b104d48de2fb840ea43717dc312520f870e121a906cfb70abe3f22903c44f1e4d47e607391f58c9a0a628f8c00d23b7006408151d990861b3a8ebc097018510361a4840c84cf0d2413351cb899a496a8e4c34723e146a627b91a884db06e413651a78cee496234ac4990d2945a692a9168a34706e491b519f86ba47e28b6c497234d40e60dc9038a2cb3c5492351618e56483a7f4c33b23ad2376175919e90e306f48b6486f834e49aa436c4f91fd121ae016921a90d31abc8e5485da49a237242dc4ff2419215e19d920690ab140c8ec484d86ba47d2422c73d0c5520f627c91da9057060c8d1481f8e764722409c35f10550d5619d835484bb0d0412e43bf86c20efa28ac4f70a290dfe1af837e870b0d7c1c242c5867e0b120e4c1b30391071e0d981c6839706cc0e5425f8682097a12dc34104b50eee1b083ba85830cfc1604315867a0c52144c1b70511203619d916086a30cec1a8434f86760d3a1a6c33b06990dce1ae83728f8700d48b2436f86ba0dba215c36308550e061af838087070d7c1c1442986c610a225ac4f909691dd63e187748f831f0c3e047b38f861eca3d3c7c30f4d1e463e1879082f7207c0bd4771903e1dc23dac81f10191da640f876880171ed4005475d8f6a1d723adc7b50eb51e563da87948e9f204c3a747ed90261fb241dc83d10751e3e41e878e8ff321343fc479b909a1e6a3ffc84d0ffd210e42e885a9017217440547ab90ba1eaa3ccc85d0f311e1e42e8786904721a4411475190d21d42404c86910111fee43487fa8fc721a43f147a990d21ea23cfc8690f3d20de41b8842902320dc4084807906e201a407c845101d1fa642287e88fc321143f0480390ae200a3f3c8570fcd1dee42a877a8e8721543a147ef90aa1fba37ec8710df9219e43586fc904f21bc37e482590da1bf2411c8670df914be412852e8ef7208c2974779904e14ba0bdc77902f51dd63bd817a8ea31dd40bd400b8ea2002a3a7c74f00151d2e3a5800a8e8f1d1c00547438e86002a189c33d06250c5e19e831686330cf418c44b389f212ca238c4fb08e111d627d847488e713ec239440189fa10021dcc36107710ef61b083bc876f0d841db442d86c610b2289c4f70a25143e27b850e8a2313dc2884f5783463d5a082c5010209148627f852086b706bc1ad5231837248c291dc1bb247548e61b59238a3a31ccc8e851fb8356482a8e6c64d23f50dde1ae8376a3830cf48e651a186be47028c3c349234113a6274918684d70d241354271869209c2208c505082108c60dd8230846b06ec11a4233837608ca25cc50109710f3e1b483ce8cdf06f4337440b8a0a102a204c5050811103e282840e85a70d1c16942d7868e0b5a16cc34705b110de1b58436864b0d1419241df8372077a0edc1b903b507860dc81e0846f06ec11b4293837a0a4a14bc1bd052d10fe1b5843e88730dac21c41d983720762244c5030911121e2818486890b140c24242d1868e0b4216ac34705a90a6e0de829a852b06f414a4299837a0a6211cc1bb04710e4e1b38392887b0dac21e44818a061202241c5030905147627f851c8983140426044bd8a0212f225dc501097512fe28084be8a37)) (q (ReplayFast.packedGroup 6 0x316ca0d819106920d0c6868ceb19ca18441ea840f19ee33c41f98b2904ea2e62a02c75500cd35a62a8859b0c22183c6b44df18aee166a6e5c191030603126adc3d507c233dc6788d110b6a0fcc04288130feb1fd41dd4c2586da32b462d8c251b9634341b987c70e92356a612c36d195a316ca0d8dcb1a1a33ac66d8c25009208246c1d42d109932b662d83470692489c1088df1195a338ca028c96995b37c462d83470692489c1088cac9aaf316c7288d571abe35ec69f83e10482318a6abcc5b1ca2091c11d8d4518be0f846ab4cada872505c65682a31b05505e15494169be30d1c62d83490b0637c2a0fc037005a30926a2c23b1ca23512a0bc29d287232a2a02c29f2872337a90ac02d285a0dd26a1c23b1ca2350a6ccd4391b3139461a28347069208cca0b82309b97372c2ab855519c9372e6e585631a19374e08593b31b0f46940924d5ba83633ac2bb93f303c6336c2cd861719ed34562b59404995f150c33341dba872076c6728d8728760a8c6e98caf0ad61b9472841dba8720d1c1a181db19be34541828ce29a2b0d141a182a127ee34520edc3450686356ca1e829d27ee076a728c347069219b429e8df183c2003400c81009897083c9f941db83b600dca0d8df11ca236d42bb941f041e312c024942706e5076e1a3834903c6076c9f985310a7a48547288203189550f6a1c8d9f068a0d0c9fb4d5ba8720a946ad823b19a63502a1dcce5054a361aa1cc345068e0d2414a82930a7a00640f05437811608e2a1ac70f068a1c641a38349286614ec2e781e1002e08c2a19c3450692092412182331a7d50c6015942f809250b63e7875b00cd32361a2834304820a8c6468d1f198d50ae1a28349285317340498238a84f0d1c1a187cf0f8e1d6c3a480690b3a0bdc1828db4a84b200441354238b760eea98dd31b0f4950863a687d6a83f0d1c1a18302a83b13f4053817aa8370d1c1a494198b1a017c0f054178a76005c0f054158aee0dfaa09c0850b760ef2a08c76902494c4632086649a770d141a380e70c9a0a6a69bc3450692500a669c34506924c4262dcc5b19a5347e0af832e993b190c14a4c5b9a6e347c1528d3b054632741a28343065e0cc40af86e518b5503e1a38343060950363728668a817190499d540982c2459a371c6e30cd1501e32094058dc619b2a01c08b046150062bb804907094ffe2bb921ea7fb11dc91553fb80764fe606e81009a6f0d141a382952702190c64e82af1a75316e69b824d18b54fde3728330a7eb190491c53f3868e0d249f8c05303b14f3e24b93cea7df0cf43548822a7db1e7c3db426b837606e413553eb88661222323c64b0c8d4fa635486cca7cf1cec9454521835a14829bbc4c70d4e1c940ce9377262d4f968fb8370a7c719dc085872b034204943b187690ff62144239869d06fa4f862c883aca7bf051435e84bca6f31c949bc53dd815202ac01252bd8e6e4af242dc1af10b54f6e34282d8a7b306b48ce53d78cfa043c16253d5864e4bea9e9c22526294f4626a8154a79f042c33b8470a79b1e8c3d653cb8f56219a9e4c4d515d14f1e0ff8fc4a78b4f149e38fe303f6425a9e3c20904063ed29e2ce871d2a07f473551cf811606ec8e753c3899e13345fa53c1833a04c42649295a52a144a9adc19d26b54ec617593b0a77f0bac084867905893b6e76d824d04963f1276dcedb04923af29ded3bd1daa092475753bd849a092c7da4ee39dc6091c7f24ef1a01e43641238ef0a777125c24e8be0a2f345e49dd824d04923b629ddd0cf048e3bb29dcc5d70d9d4ede08c8488a76b068409453b38cee1a629d8c10926014ebe07280e103294eb651f827f15254c0639581a1093e4c029d5c73d23614ea635384cb24314e9e0cf872705de0d4240fc3470602207a09cc345027206528c2c6ff0d6e1aec8c2854ca67b08d42fd933ca74b028c06153a38c0602e420753a18482336a9cfc399072e086a9b4c10f26d14e760459398a73701ec06353998b8608d29cbc235011e022c062529783464a5a9cac64326414e4e321866aa6b704bc35584c906324d6c0aa4839904620e205ac0b503aa09ba3bcc4f7092a042c3bc8516a72315ac33341c9808e07229b6c60326d94e3e2e58236a71b05bc18c538b81de06640a953898d4e1b3296fd2df02b14e1e134822b23114e161458f6ca6f713440d0937aa6eb043c9ba53838f321d929c0c0db05254dfe08c8486a6fb06fc7e4537b89364de62899377a4e21b2a9bac4fb067a19f4143937385864dc63d386fc82f308940bc52738e4a49ca9b7c36b06d212ea9b6c0b904dd4dae0df8fb4a6d319f41615367a336489493e43c98792050c25f536187824d82944d289029d4d96087867d248d4d8e09f8194a6c31bfc38184bf26bf06248ca534f860247843808703269d4d763b98154a6b71dc43d853598eee054a3a7c0470af21d3a9abc7730d954b7696e8154a6ab04c42595353831212fa9a8c7490a5d4d360e6826b04d21c449a6534f839a09bc9a6c18d05ad49f605c927ca6971d243e3421f80c607042c8821ea62706a49895349814647fa9a3c387081d4d161c38408a68749c428953418312031a99fc7670f760d5299ec5cd23294cee2b3866aa56b1ac495a53398716102a931c19d093603c4931924ea527068c94953378a66150c33552db846a08c42e692daa66b) (ReplayFast.packedGroup 6 0xfcc6f5930987320302983c4ff0a0a284450084131425282e8c78e1909fe28ac2828a0b0e2e1c142098625145d4a46425869c944b350c2808d691c524a445128421142d4a46983875ea2d3350c27f85030a02129471c916925214c1e27880fea57739546a184ff1c72117c948ca15092628428c7c75f07c6396e0c9818501891d7e3af8e430a02396c26384d1141d396e72184ff0a0228842658a108ebf390c27f85010ebe289451584c5142d1d7e687918f198a1b047218d430066396c0a4832b25220a8c6cd864324560a6471480cb089a03e43af880f260e4aec26e53079c86463c66282a31b3648ac714844d14294aee24992331c714a468c78cc5055e395272dd18f198a390c1518d9b245638a422684ff0a02396a915c5030a02357a8c7d18f01fd47d618d832ea31f343c8c78d9b054a39540af8c8b0dca0934727518f8656036c14c91f50c86463a8c8c0430201463e7218e551c52112c6a184ff0a0628442528a15092638e2734c0db02013976515865d1451396e5078a11099226aa725c46d1bd536d6053931c9a87350c50d8e189b5f158c6874a1b89fe140c2828a031436104c50e4d9f8a0628326a9cd530a29367640187c69b331c5c38286269aff119c2288e551ab735ec7144c6b98d60d526a9d2810c3d351627f85030a0214145fe8bff08262f1a1a7c731069d350e38b87050c5931ae94887bc98cb4c1c3654c2386da322c2aa92331902354c6bf8d5b1b3a350c3498c6b1a8a0dd46118c6498e70ae41834c65831e140c3898505060e318416c9033075131862b59392984731643e3874919161a4c635856b1846083c6328c5d047615e4630859b0b861b946cc4c238a061414611821b206650bc6394d43a46632046a98d9d1ab6322c2aa8d429b3b110c6b48c7c9ab7356c6454d7fa46632046458c9508b61a342aa8d5b1a87350c41787cd1a8a0dd26a9cc531afe354a6ccc6070bd135fe62992170c8631a41518c589ad3140c2808d689af719049174d6981ba10e26afc36b2399356e62c81fd18c935663748d5782c613ca6a9cc95055e31626a3cc73206631726a2c03718b1350e2aa85030a0a4ffc6399033231e31726a0c7250d9d34ee5438d1f898e29fa688c7270d4e4c22682c4f709a2196c8b08cfba4a21a6267bd34b0b3533c60be92ba99d701340e34ce58cf24dca671c7ab062d337e66f82a5054e396a66fce5d055e39a266dc5c319af0c6c11b4ccd8d1a1282663c2350a760772656c13b098132a604085b507752ca62bb8b28902710b4a108812994b0b1c0ef41c98af20722650c687276d32361c980550761319e93c8374989f12dc91c41db86a230ac34c400783b6001c6468c670546313a64bc6410cd532460cd932e991b34dc6468ca11a6e0a8c6a04c8d991a324465482af1b3d324664682a505463332646c3450686323412183310dca331a646c24305460d141a193f71b39035606a863b0859321ea0e882698bf158c01b837298b715aca034c558e5a1a64618c35518571f0442941db800e076ca078ce28e1f057c07f470781ba459a274c533195d076e62a81db192e0d141a18d1e83b70a7c66f4007800e315469d8345068e0d241a1829327020a5400e85430c8608e466b833119f6339464b84510e1e0d1438d870706920d0c197816509d2341437583db19e212a45c28225165d001e0ed8007186230ac6484c3183b6001c1578c4e800f001c1578c2b1afe08ec69b8d58800f0d141a38295194a150c003823b194130ae1a283471939076e1a283472701001e1a28349286d001662d8e511856321c62f8005047635ec6188005000e155c65681db18b5317e62f942b1856001462d8243190f50e46a04c5f8ba20014a1a8c5a965301245944c4b8aee311e307859a987715dc6174c2b986230aa61bc0670eb2166a618c36d000a316c6188c8719b530ae0028c5b185639446188c5f0476318a618cc5b1ca2001412382411a7d30be30b859a9857001462d8347069230ac0298c4b03c214eca198c2f053a350a617c005000e155c6568c5b03b635ea615cc2f19d6316c7288005000e155ca0d83730f8a1f446468c311856090c62383db186e30ec04285bb07e60eea646cc5b1ca200140038557195a506c10194311a8e076c1218c8c99d7316c0028d451abd336e62d8e51000a317c1218d56990f0f841ea94351aad30be002802b053a0a94643940f185d321e62d83470692014c62581e11b6a14c429e866a96530fcc1c14007995a316c0038c4b1b5e001414e8d98800f32b462d941b1652001c7258c2587c20eb2003c005195a316c1218006965332b46438005195a316c12080079ca2354a002c00518aa30941258cda800b00145948001195a316ca0d8d0d19d6507c6728d5b1ca2335a002cc251652000c6568c5b28360d1c1a493f300a6078c0f08d0d19d615cc0028ce507aa33dc67885b507e635a41dd87e11059001662d93f319b630946568d0d0c2215441a3834900a607842b9853d283633ac0f18b29000e00040028035192e166c414882f0e921d143e6838506de11ac9158cfb084611242978d050b6a0f646784c25965232b462d941b1a1a33ac68885771b96505c1ed941f0aaa33c467b93f307e6078c66d91910c2e1d14414859a965330946e58b29282f33941f08d109653336c38c8707195a17443138dcb184a))) (q (q (ReplayFast.packedGroup 6 0x15e46bd8c35088232d44b283df19ad34b66b48c529a4336348198d20986b140c2828d2d2066377a034d203008a01a2614c5030a0a30d48198c289a47140c2828da52066348a6a3cc2308de282c6a38d571415351e28185052066351c6774d5799aa0a946904d47854a363266bc5030a0a351a665c20f246131be3be87529847314c06d910f18a632d4611919118dd32ee18d823298c3022c66b4c598a0614146ab446f98a632d40048d6908de33fc62c83db07c20f8c67a8ce91a121554224836f0f8a1fbc21d8c6119c1327e045823488df314c004846f193e0f841f18dc9006e35a471289650aae48cc71a844306ea1f1c3a48d77185e385a64fccb51caa3212237c46f18a632d43878c9e88df314c6b48cb507a60f8463b8c7d246611ba653c75b0fb511be640844108dd327e6118c6e98a732d40048c53193e326c2ab922f19960f84659803706e61f1c3a48cbb194e30be2ab81fd185d4a062808505011a0f3a917cc9b0492329a8c7c8290b3145a63a291a09cab308c1ee8c6e9c9f0bbc725c1251c874a1c1a84e0b9c1612a471640d58892035271cc4cf1c5313545f44e198d8a198a703c65f17f137ae2f283389bc7036c07d4dcf87460fa26acc4ff0a0235626d7c3f304e1366e2bc804703ee071a6bfcdef206634e23afc16309fe14043af4d718b8608da6abc5790aee355666a903319dd34d60d1873306aa47547ab4cb5812e396a655cd351955327e28185050af215dc64f9033196934d61528c9a9a1f2fb45f984c91509331628185050af215dc69490331bb5322ea08879c988b140c28285790aee34948198dba983b0df41d64a258a06141469790331bc5282e28185051a7a40cc6fa49658a0614142bc85771a6240cc6f3474b8b8617a226eccff048e35c2256d2810c3911be254819309fe06142808505177e2fa4237850907e64c246f1446f89fe14045f4850317be385424a918e887712a406a438581b60a62114c46d07e608a21c1c38309fe140c2378be4870713fc2818259893e4eea114c4ff0a0614140768bc8801309647218009070a331407f815f01e500261148dcf001235ec71484ff0a060e8c1cc8e391bd63864220846d07050e1600482291b9e35ec714843b09fe140c22692331c72047462283991bd611b470c83838a122f8212cc2291b9e00246bd8e29087613fc28185010a0a1b9c279816307a2331470c8e07246638e4223811d188a0e646f5846d07e62ef2114c0091af638a427f8501045235fc2248cc51c861b9c6ab42299b5e0964919822884e301342bd838284530dd43e2836d001235ec71483630e2e064c27f85030a02141471c838517d22f845e08965084a11b46f590331c9615cc3bd83b51c0e45a46aa827104522cc21c2ce390876140c24a849f17c903b624f8bcc801300246e7838507be390c0768e550e2e1c3438284ff0a0a38641f08e4f0dd618943628bf5178a104c5fc43858012373c076843b09fe03cc1d18e39070a125c237c49517e50e1672a80091b9e03b407983a31c721c141c28e070e1a13fc28183d107a6390c70c8e4f0dd614243628c08870b0e646f5843b0a06141470c83f31786125c5de41b78a06140421c922f003214f490140f38326061406040ed86ca395421d85030a020e1466280f308a6117c23280ed1c5238e472191cd263a366c1ef83950746393c0db83d1191638646f58c451c0e0d7c024808107e61d2c3f08ca8870b39540c981851ad238a422584451c8638e41ef83a30181002672a8a250012096601b8d0e80133954237800881a3494434e40099416331472a93810c664d2c2af83750f9620443e287ef0efa1d141b6843b05ee1974a078e43095212b470391691aaa0024a0384dc801310ec0d0872b093e4fdc281843b093e1cac0d08c1d09ea1414215800901a204943b187690ea2214434e86750cf20e146f590331a6a09640e54a0b998a39549c086332696157c1ba87cb106e198c5058e43281f058c07f535982624d62a03c14901fd282e25486c51c0e393c8b483db1aaa282c64553819caa140c2809380a6973954281850126964e06714836b239a366c6b49380a7ff042c0d084950e4a4994289534b9caa157c1ba87c50fde18cc214923326954fde8b6806327c54ede02a9202a7030a9c6624a2588ce113c5128cc4a6e7104c5f5534b89fe14045f48e39265f124c5f6531d88ce0f746e74e4b8a06141471c8c8d1c954aee27f8501150e2fbc2648bf4a2d314042828d5b812617341e74d4381b6288e321829894170904687475f8dce13ca237c2af1a1d10ee2378e3903260614505843b1c0e45a46f5839d018110ee6a1843b1c52356c3af87170e0a13fc28083d71c3218949838421144628828b4cd43087638a46ad83f31c31356e2808505140a10845004a0b887638a427f85010ebe282c36084f307be058495d8dcf08a2331221dd22f0a0635a466286411caa10ec1538d9a88df45a46ad8a0b1a86463c35391690ca213fc3af84c3183a1c5c0c9850309ea1414236846f1bd640cc2108a1114021c943658859104617c413789d2a5771d7c38b870507c638643129306a31f13fc2808a21091a283a8b4c48b257633148b48a259ad238a2511c4131445282e8c7875f0e2e1c142828a25198a282c2788e190c4a4c1c6bf8dcf07be0f44703931d01ee26a298ec193030a) (ReplayFast.packedGroup 6 0x32d42378c851b320f4463b8c790452286a079c59100d21a4c23684ff0a06141462980f303160f745de8be11b322f8c2098e1b0c2235b20c5c59118a603cc349862506da1d7c0c58d088ebf140c620811d1419189603483830c4a110423684ff0a0632d45f0850918f118961c18d7b088d0e0e3498d7b00d20f7c3af83d50e2e1c1428185050b220f8431283831c2e38947018e470c1e0fcc2368bca87071c5c38285910c4a13fc28287fb1c1621ac6fd83831c2521ae281846d088212a45f1860f1bed1fee3fd87170e0a164431284ff0a0238b4709860f0a1230323fdc5030a0211b42208bde8ebf1a4c1ef83d51af648cc03485010a0a16446ff8e351c4212a41f08d991c7a385430783f317a51c6e01d81008d2748cc034837d0b220ea2337cd950546340a295cad515c6104c57244dd9a762a02223c4dd18f910963fd884688471cac9e041d383a648cc69741d383a601a41be859109160ea20e9ccb518ba074c1ef8d3083a732d462e81d31a5201a427f85050b220f8469c8d991a560e0e284860f07e62f620e9c59100d20df424581d3196a31720e9c3d50751062e38d8193055e0aa4151818b1a7a36dc6d08053041e0b1c652853d0d25062e15182a903160e8c6928da31b16083c163830683170a8c1548383031634946d18d8b041e190c0e9418b80d20a8c154856f0316361491586430cce485c6d486e708da36b46d987170e0a13fc28185911b4e1894284860f1809062e07980690e2e1c1427f85030a0a16446bd818b07be0f74212862508da2f8c5de8be10826108c695418b8ade35ec03482a301e61c5c38284ff0b22062c321866d088e11b47128e130dca14243128e2d0c1e2fc2223c4ff0a062f842118d310a1234aa211c503041e06fc56f41d38e2e064c02981d2831703ac27f8503030a062c6cb8d9308da108c6c783d502ce31a40a68a8b0a123642211c5030a0214142548bc707e636421c1c2a305521c5c0c98dab1a5e365410780530c86074e16381d9052a0c6c8cc40f381e6074c6bd83831b82111c9198dc4870735ec2318451242638920e9c1d301e60e0c1578dd68707074c07980eb0a061404233924106d647341c141d381e6074c67484671a31074e0e98d7b19fd074e079845119d103ce07983a303a60f741ef84230a52117c22384251af632541268e588a5332041268e3c884b31f41268e2c884748d46818cff08be35ec68c40f388460f7c0794423a466074a1dacd1907070a8c6d04363854a365a0e9c1d31af60d8c724845f1c690d8e23284591c7d074e0e98459089a38820e9ce25088e38d2034c0690a0614146aa40698b22074c0348a0b04920d8c1578d4686c7140c2828d7e80d301a40e9c5030a0a35948198d1c80d3164403481d31852080c1c1923308de140c28285290b221c5c3828627043634e43088ae480d348cc0e98c2904060aa4691852b186a0d8c2ab81b100d213fc28185010a0a1644512811d05463484321866f2066347410d8247138226ec4e189bf19ae124c212859d10521dec2d983b5084519be6938d65058e0a5418d823b1a9114ae2958d7b141514ae281850106d647341528d2088474a0469443838b22314c28185051ad230d42959033070619bc6dd43838b2232d466b8c531ad230d428285030aae14ac819836303a630a410181b100d20db41f083d5070637bc6ed8d99095237742da8d45188e108c9a8452b8b22314c6b48c35196a335c2958d250cdf110c6e4452b9a4e0f7c6988395088228921c1cdbb1bce0f7c1ee8cd7049a37ba0e9c66f1bba19bc6b286170e0a164438b862d1a4e0e0c295853b0a0233bc0fe886b196a314c66b8d690ebe4a0461a8de71bb612a457981d3041e45cc691829d1a4121ae3378d2719de014c295853d0e36064c15182a91a42348c163820f0d270a5418d826c8cdf1414281903319aa14142819033073234941ce8a250b2219bc629845d0aaa00d41ba87c70e9234ac0348c2f1a3919be282850320660e0c2c880eb08de335469c82491a390e0e2818505141619bc819839d07322894692868d08b60e0c50a466f99de282c1578d270a5614f42c88c53054a0aac6908d23058e19ba295d3b719de1a4c69093b71a4e1644295922e8d274edc67782a30b2233bc6b28d47049237ba034c5910ae615e42bb806918524edc6c685790aee01a461485731a4e3164295c2a3055234846ab8d2280d346442bb857900d234846d285730af215dc2958d27240600642c88cb518a646fc66b452b9caa122c03185030a0a1644294d033075d01a672a89650aee15e40348d2302421a4c50a40699caa25942bb8579261204740348a0b0d1a2852034c6430af215dc9158c352612033c72a811d005214a429585730a0614146229033240601a4435804500321d4c66b8743053201fc18d8d1a988b1c5c0c98d27058e0a5c14a8019063646640f0486b8af215dc9158c35019e395408e802912ca14a429585730a061414819920300d2011400c87530eb61d0c14c87cf063621ac68d8c45010a0f5466253098aee15e42c8922f996a314c8878cd69a43140c2828d20a323080c62c4e558aee15e46e4d233144936961518c589b1b32d4629870f19ad355e1078053194934b63e488350bb125962bb85791a5a282c6bd8965186a110c6224d2d8aee15e42c8844508be34b461a49658aee)) (q (ReplayFast.packedGroup 6 0x36b44b2916125094fb611f8531223a3bd47d88ca5054e3e7297ad241239a085418551cda48201ec8e64f3f8a6614c48fd8f3f01893fce0cf92f49f9f0a9c77a4eff9fe63bfc1538fcea7734ee47f753eb943e4f429f1d1f905b104de09b8141066d4f4696f8bf6a78f07c49e1cf9704963aa29ddc9c515fa125c57651cda48214dc299853106160d5c2b88605259602bc062803900e20c1c04e91cc8ae30d5c29b87190e2e02b48fd8039060e15c40ca82cb21d24cd22b8c07123f600e405686030a6e14c438c87170ae202240128379275e0ea48d58c8ca7033fec1258eb4a4834e042d69240a77308fc7d053b789ca1baa9bfc4d51de14906299853126fe181405780c703562a86920828104ee09fc5505381a702086c29985310e16030c9db860522e3327c05780c7034a06ac0be9170a76f1c2c056826323ce031c0be81a522e30cbc8b88324a70f27fc5da849b17454e160a28324a703374c299853126fe181492080af06ae031a9bfd1e706154c7698e900ea4834904567827515554dee02f81dca6c7398c0f88e70a6a347dc036519180b646429a5d007047e3ea29a4cf090c223c2a994c0471b054c8e7d7823d1d7d4c7611f8faca1d302c48744e65847e3992755c24b047e3aaa73accdf1ce94c667fd93170496098c64f8eb4a2e71cb40cf9172a62f3fec11f8fa4a6270d44615869ca613197c07a849d1eed322e91780f519152dc6085810916e14ad695a92dfa5be289c24c8a12a5bf127c24e8bf0a56b304c516849b17ed381e32e8e06a2c306248b08268a523051409d8336a50b4a140c69386a50b1c6438b8711032a4e1416c5259976609d45a452378342127c33c81090e5648da920c27d04e62c7a91bc517103247ce3b387a3109648da637c02918dd1f6630187190e2e0e4c8f980170fb148de6928125054e1a6291aca491c6a2c627b4c0ff1ecf3da47b35145893e108a7bdd1450c22451a7b4c6170c263dea7b3cf690c223d9a917c0f50cbe0ada695c5ad044133166628d2aa42b1c8432e8698a39b1c643889335004a0b640718c588ae301c403b85370a660e8c8fd85710112484c1f28025027e0f3a8e4d00503e23e428d3c72b0342127c28b4fd1854e3f428d1c3570a6614c405691fb1ee6468c6528c612239468e78590131faf0a9c7eb5193854e3e123ecc05d25f646d413447818f021f648d051918596077a6e9cdd30c2646426e9cdd3201d46463088ff8a30b012490a5173a77e4fb41a84e25835a14cc29892011c494586190809125f543c638c8717052e0a5418e80df032943a60458268a1cb499428b4fe981ea049214cc32905313dce38c871702be18a27a2c5310e1636b465283249e83063405f4f3f815e1812778cf5723aa20323acc75900cd3b6e0d591e09cb301246c14e558d56496271ac0ef27c538b6299853123ce389696986049c3703bc0cc92de9c33028c19c40d181a2145a70bc6790d39385633c92909b0700b46c14e0b828a1302701c81b107618626ffc2f105de28b26fbcbbb0cba2ee26f7cddd1bcf2ee413a8b4e9bbb0a0413b8b209bb72bf41408ad09ba7185c7fd4dc984c618126e2c0ad1b7706940634d9b805a31be0238d9b18de019a6dbc5790b3620a4417877d0f9a464c1b94cf799ee0dca6d9c5790b3536b6299853104c6077400b82349b5707c47c64da987aa0eb214dc5350a620b1c6528019053510368f9840c9b4f125c6e94da583424c8a6d1c70b23091de60d087789b4306f49944d998a9247222acc5591c31311e2a88c469b2f00c41b94d058e4234126c9cedb1de1364639193b89b1b06749e84d8b8e4a4dea6c2c493234d35fe9f991a2911706744454a1fa4aa287a237c4c908dd312e2a88c4a9af70d04a0e4d6d89924f0a6b2c4cd2509355e27b916091bb1cac46e4d558e7a478266ac11519a907260fb81c89a9319fc9f54d4783364c6269ec19d262d34ee27292b4901b1ccc4064d39815e48da698c17d03120312697c27504e6230a695d3c503f2081c738404f8116013c02991b725f608c21e2c3c50166102a694c68726fd349e2be857f0e39341624c8d049a4b19e41614d2389c64c4a690c08b010e466268ec3e10185346e09d84bc99df06a428d4ce98e221c2c327925299c31ad409d842f09ce12f22e2c5c5079d335e02c819499ab074416b4cc580c64f1464ac20504164f1a640c1a5015606520e3c579038d31f663e82a3055e43a263ecf6b054a3d0263ccc79054a0a8c7af4c799e7e0abc8724c6998d243c41578f4498d30a941518f7c98bb191c14c4c598a0a02bc0ca4c45833e0492445c4c90a252226444888b0a99111e24984468fe7203c3f94c4189ee13ec6034c35936203d45424c298936134c7b94c0d981a03dc07789f4981b269c07a8a66943f287c5148a1f0922301a15ac28705692f4e316821b0bea07822fdc5fb0a992a2e26f83c126c2147c0be8181097e1c2c8ca4a258e663fa250dc281253d282e0d7873f0a392596045823690d71c0c38586ea8ff704bc395819d0992144c40c8815102e212c3d4876d0d3e470415381528ebf14049b14693835a0312312c1a5269111be098819d02a911b60cd928e888f1cac9d943839eae0a0c1b6c8210f824742114c2af054e3382079d233070603cc0c5ccb5190103ce1c18d7b088e189403483830d26164423680f301d6) (q (ReplayFast.packedGroup 6 0x15948184e618a7214dc8f74e35a77e127c98d4b3b954214cc29886051c4a02bc027856d0aca088416d812b07620eb4063848b070e069473092591ee609d45a78a511c6a2cea7b9cbb9175638d45364e6184ee0a046ee9235163904ae09582770502273a095c9fd04ea276a027c539009e08ec124812b0a6a01ec2d6821b1ee602b413181cd1da239840d590f1007e439a730c539025601ec2d6821b1cc23dce29c812b00f616b410d82210a6614c4385860522e2030a6f8c0490eb237c201fc03f1ee5513e0509188a89b1cbc7018516a8970d2c1825449870e1812721c19f01de390c0935447a3120b54a1cc0e3032947668ec87b8a843104c9d853d5893e1cac9adc129234a1a6297cc11905ad43ee0a48338a1cf3c7c1519062a063086c730c1cd19d70c141104acb8af633aa0e3c17f090d04ae0e3812b03563cfa095c1c7009e04ac0278aa10492071c02780ad15962b3c06180630d262bdc39980c5138a06945208ae52872498a565c247015a180c0628ee9035a3a4a14dc1a50189071e02781bf038e14cc2988e61038e013c11d824915960a6a7a2c09b02b64f5214dc5330a620a6c3028c9f07e241bc1bc841920d61f9c3e38c5e959709dc0e381ab009e08ec12485330536327c554906f1c5a185c83c83a7136641cc2b8c49f15590a6e050809d0e0606ac76d8533015a511c2b894490ace259497d829b20f6418c7b982a71e3d071e02781bf038e013c124870315962b3c0d6809701464a2c95e8a410986137c57f819b15e61c9c6d6c13126ba4e22565c04f0492071c3818281057706b404b80a325164af451b84c309be2b4c5658ac70e464e24431877102ae03c44dc41c7809e06fc0278aa101460aec11d8a41038e2b3c57b8733015a14dc38c8717013a02846d6916125f64a140ca810723162bb44e292f5092a4be47f94dad8142027404b85370e321c2c38b8703018e35fc0299189004a06543af813d15e64d6c55f41c7938a02f40bf817d154202b411d82490a9e1c4404e8dad223a4bec18d82d925ea3d141bc9031038e376a818c0471b060c0c87d4f45a5ea0c0c8184dad959e153c6d68e8306f241ac6c1804505de0cbc7a290668577180c11d8249050209fc7498acd146e1cbc15d819d015a025c29b87190e161c5c04e80a121ce07048b092fb250a06545588107231626e456484950cfa4f0428b8acb10321ffc238841f09820f649ef50e7a0de36b481f42bb8a661c440bf906f1b5a259418d903f05b2439c55882bb06064412749c281284139867498e610c093a4e38181ab015e389428f879307b20e742054e61a5fa398419b94491c4939860b2885a99bf337c73082a31d25512605680a1013a1c0c0d58edb0a6e1c6438b8071004a4cd49925447835638b2948d291097d4f560d587031db602b413393d4a88b4bf419c415782ae05a40ac542d8cba1c8c3b787711096218c91186cf0de650b2a21c2d9060d04d638c8717231204e40ca92fb026a0754012412b83ca092476882471b5a3b12093c12b02d6049aa20cd930c2e3ba2a1fc0f724ad50f60b7815284cf1c2c38b87030e224644133543b90b21b2269ec4d51a7a49c46c84f47849208ec7a382af054641ec63090f29e8f3dfc78f82a512ca0c6c7a3542d8c221a5a605c495181534ae04983e8809f013c03d8d2aa63b08fc7cf51a3827a01e2027cd2b23461c0c0278edb0e062a84301943d1d5636b498e53c3a5ea0a044dc82e115614c76a1693c303da2a840569381018a4c74a1d543d95423aac6c9942d1b5a081c0568dd3018a50ee41592f4a633024c1e741c7959e2acc4e28af70e5a042424f8ff2809f34ac8d185370a661c0c01c8edb1542071c05d80bd0ace013c98c911d22c2259494282dea6332a8430185330e064c6498e9439a80e376a98ec28104fe2b142098acd074e4f62027c5370a661c6438b8fe51fce08fc7cf8965009e0c6c8e78fcb9f960a9c77d41c7a34634ac01c85370a662a8405d80bd1ba6071c98e911d22c2259494292f5286f081c0f68f94a63b374c6d6931d040e1f6656782ef1389071e12a80390a6e153c29887190e2e3f947f1823f1f3e36b404591611f0e06540f8857923161f647ed859b009a20a43be81c6a86b1cb47f94d2b9a56030aa19c9c528630bdc57e542da77a3f92695d1a31b3634aaa15d42b05ee0b8c4f4542b96fa0b845164d9b8e063b6a695d1a31a56366aa0fd42b050209dca0f542ba84e09d41788b4ea84f27f417b8bb8a83f377417b89cea2eb45d488286112205366e8d18e251b3615a46ed8aa1015a180c29980c7283e0b7ca03882b050209fc98c9421958a104c566541f8a9e3f947ec8e6b047e3e7c6d68f8703de4ca26cdd1a3154202b429b8711018e05fc0d28d9b05aa20ac04e80a11b420cba6cdc25506f20eb48c182df1fb239ac9e28fe31b363e1aa0ecbb3282f29b4a08c4231761501e9f6827d27ef0bfc4fe53ed938a0bf456753d180b6077a991cacf15ee29049bf8afea5eb271456782e51565490610281ed1cc5376e6ed827d04fe2ee28e6c28104fe175c56951a3a5ea0d5c8d18f3e9d573aac99151a3a5ea0d5c92091cd042a159c29b85330a621c6438b87030e2200e41d3839f233a02ec03891a30c0a327c205934b011a00949d78481143e4f4413b827f1549468e1ab85370a660c1c7b991a327da) (ReplayFast.packedGroup 6 0x532e0dc81bd05a553262e38c9ea98f06642898819102e1d9c3b6943da87a0492a62c4d50cba523ea478512a8770684077815302de50eaa61c8590d95530627d8d650d4e202c4334f7d9efa185c7b5457d8afa16c2a5fc07b044152f61808eda8bf717fc2fd54bb82120baca5cc679295952de390865b0d3152ae08c94ab194152d617794a8a34b469462254b3821219e40cc94aca96301ec90054af89161e4aa54c19f295152b607a865f28c952ae32682d8a95303bc72554058052501429754a7839a0b6488e828d12c9529603d81cd0232447416c828d12ca030aa51c17f018d38d61b58367090131be71a8c6f1c2d52861f180c2a76306f41b5864d0a994d3e180934f039a20aa10fce352762087c70b4cfb8cbe33eaa4fc2e71c2d52761538fd2a4cb126c0d080f124ca493aa4dc26305b147260dd81b92239082610491c8807f17e43008063007e47140778f45275952668c58486841307f410450459e8a47ea01fc1ab015a00fa104c1e5208900fe03181fb0412471401f8f08a8ff369434fc06323cd1a6e34f86ef0d3551f6a3f8b22a62f51f41398275158d41be8379316a92319743959490a92f139425f5495850e19e415994970f2e05bca4a549785661e5c3cc87a910920c5c3768696a92b1e7c69254938cbe197457454918a1e523e40c88171096210c34c86f3244550462439411090152360478234a917522c13a827315a5522e591827d155d3a96574940f0cbe3a92a44d34b193e45e2a43c4c1030e1222a36c0f5147541be124906ea69751b49a55473a8e64a22a42c6a70262520e36594818ee6054aa39c24928e551fe590865b162d51f658b827d1549518e32e8661166945dea318858a0df41bc11d8ffa9d933b248bb52898e424a2434f4ea581ea43c464f8ea4a8f71a9c93a9388a8f3270c13989d8a8e351e41399470a8f32c7413e8aa8a8ef0bf442b4c1d80c630729a1d34327d151d606380ab17a551ce8bb823f1d93327c7d849cf8cba3b224d9c9b304fa09cc4e749b3936609d44dc547184ea2b32a37d46f04fa09cc590546f955a09d4568546d847609248394ed180f63b428ecc1fd03ca39fa81ec721274e19748ec467d8d4e19f26d5cdab207951ae2d493eca07b3fe40f2903ca4d34b2c9344dab83fa36aaa2ac20903de07ec7ca4e8384763a0a768d45504353aae7688eaaa8d30684682865b0de6362aa33c0f102ad4a2694486cea8cb361c34c54638cf24fbaa30cb07050e2c42a2fc49f0e56145a672c10919c950ee9328510a7db178c06c53d781e2196c87853cb82320b62027c04f0b5203642f1804ea6e3066439084d5093e4c8e9a18d409ffb19e47fe417193b609cc4e2404f809e05c2955c27f04ee26ca8f4c10f08e13c0687492fa9a7b197469e4ea781de03d45414ea59e1a091c7534ea39d46185c78482471d493a8e75182471e0145c61758ab298df31bc872433f8cf20cfc2f58327065a2e2c60a82870d521c849b88d249ffb1aa49f7943a9fa30c1c8f04f9f9f6208f47604f3fa3d2144a716c72b15f9013e0d5804f00f638b278ec12f22e13bfe782823b1e3939d6540923714b131a663e8617159731a477f8acb202131f663e8ffd1fa23c02027c70302e23b6c02783070bce3cfa653c0492802329c0334cdf99be39d279fc1ab0a7214dc38c87171c5a3cfc0388077017602740519189004a4c9419b4ec98d921bcc34c4eaf9f3e3abc11d8ec89f3f091c11e8f9e95970a9c1578fd48f031e045654ff382121ca49d893b50c2e1da63b488511c2d19f619f867d26e24f5a61ac0ef18692cee07a868f8cbe43c20b8c68f167605c44e2827d13f905c659d8aa1015a013c3818f7302e139860858ff29bef069495541719bee2cec0b88071154202b43478063009e1c6413e8ddb27da2bdc24f93cb02162bb47309322a8bb2b949318a409bef05c459d8aa1015a1a3c02787031ee62ecc0d080631bb6501ca2e8bab021619dc9ea85e71bed5176395871900e2018c7308ba1289b498c53653cb893e50d291ac4df0a3146f617e82e516f91fe69e58314825346f4094468f85022cec55080ad0c0605c402787031ee609fc56689b915a2127c13f8ad10e5226e4562856d0aca15ac2e887190bd62b3474981a1289a48d440c88150ff21f8ca2e83a900c617ac1be8401229205d43479300a8bb018c56889b9159a4ec45588071073a1294650841f158e398451b926301e2134c34784689cc3069473080c4a89b0684a26545ba4b60ce2a2cc4a31a514b3e38c871722c24b3c7f95411822610f27b9c6931c4b0f8c9454b3b80f605c6712941102e22cec7b980ad009e09f42b68565018e0ec40d2848b27da4c8e2f39322a7db4fb46ed54119c4a05c45d98b3b1ee602b4027870b1bb6030c06380a307c60f6c04b89fd02fa29b425f849f282105c614081708eab0424692474780ce1d543a341719c4a09fc59d8f730c06013c7498acd0c062b14056856d0aca17ac06180c7075a0ec404b8197034a0df42459235146e205440b87e30eda10040b885e71b1a2b4a947c19d251d515e25f84b9027e48a2a2ac3ad0762128c8195453821203bc8b85451a50e311298dc67708e54a2642188489c6b068471a52358e5e145a8f7c72f0a1d3bfe6348f0898f331e477f517183324a2409250f19e4208ec78650e789c212fa7b9cb3b009e))))) (q (q (q (ReplayFast.packedGroup 6 0x69454c926517ed0ba61d183e483ab127c39582670342087c42e85070bf21c2c38b870303aa01ec0388077280e0c2c1748d7f223a018c056854b0a9217e42fe87190e161c5c388875f0ede02f404e89650146009414893af0c9e4b3c3288b5d181a53a23b7c0ad0a9615242fc870b0e22031415b81a5065e0c6c372822b0c9e009421980dd094a3a9c7a6475f8bf2013ca668e19056d0ba62a587111b32027405680c51d5e098c41542b7a77a3b8a0eac49f0e56099c10f80ad10ba17e42fe870b0e2207543f180c7018650ac182817d034a025c11082170b22070446e8b5d14ba52a49bf842316e22dfc1748b7483ab099c10f80ad10ba152c2fc804f0e2215f41858cc5159e528c55980c7018620ac050809d03aa3662133c1a1043e02b442e854b0a9217e4300804f0e321c2c38b87030e2206ac76d82db0ebe479c03d807100ee15f41838afd037e04d4196832915322e3c077812f23f6025c04e814f25f600943b78ca5275e1e6c3278651056d04d6056854b0a9217e42fe8601009e533409a8267223a4a144b293c71b251d7e38181ab1db602b442e854b0a9217f430086030e321c2c38b8711093e278419491e700f601c403b91fb013a259499a92fb004a32943af93af0b8a193c37386e507ca0e8c9a549e18e063b6c0d580ad0a9615242fe860123ce01ec0388077060e04d4133911d250a04de4b291fa826b152c2a49161026e098c09a802525ca0cda10fc27f0502087c4f089c725da27fa4f0c21f10ba17e42fe871113c2376c3fd89eb0502278410f87110bfa21742fc8ddb0ff62d7c03d80ad15ae36ec5374ad782121cbc1409265174527863818edb043e278451c4ab1a69228f6124823b1e3d27863818edb05b61cbc13f94bd13c20cb452191e700c6498c57349e184fe2c04200cd4115cd087e2008a3d13d6087a174c42f09ca12f210fc0ad0502100410f8a3d0c0627cc209827f137201ec4f082e905021cbc0ce8ab1156f12644fa4ab18cf2145c40c884b0d32197c4fa42e99b76269a10fc4010e5e0a0413f80ad0a0e180c24f8a3d043e185c2098e9316aa01ec1758e17018e21440d2881d14ca493c5c8421f947a10044f582550c0609fc1408401147a0ba4056821e8d3f49940b7869e843f0684a2f88170eda127c182821f2736069452b943b09a62d5a174c1a128be2064425849f0e5e2b1455882e9284204246374a3d88021c0c76d8a39a5da0c1a200c28104fe21742fe8711080228e43fd89b89473180c38194bd1db626ec16d8413147a272451c8499137928f638194bd065a0ca44d089b7025e50fc4de4a39a92213444de440190ba17f438884010ff701ec3f1c0ad018e030c0bf94a68803100424f81a10e5e0a0413f85070c063a4ca2f82f71032205c425876d10861f8c51b87fb06562adc56389cf8342517c40a87a91032212c3cd82f7093e197c07a922f0d32439411d86f327191fee140827f15a647344e747e3a876134c56344018c021c0ca5e904508011a7e078925688031c0c76d82db035652f424f827f015a21742a585490c061c6487783290802185c20991e723f628e455c807100ee02743fd9189004a1d7c56b44018e0606ac76d82db297a127c0d0872f04fe02b4a2f8815102e1f8c3b6947f08021a7c98044018c0628e438c87170bd605d4083810b0802065451e837d22c232841318a3b01fe190459d547f834203bc8728da502de018c0a78097238943be3818edb05b6013ca5e85f90afa09fc30194cd066e0a34a3f84130c2643bc6e98a3915ba0a949b8547f893e0684397945f1032205c425884328fe29142eb89cea8ff127c39780ef28fd53ee28392dea9470bac24f81a10e5623143dd880ca3e70bac10f48c5821219e48f9485d90ba01ec02791c9243a02b438888c506ca0d9c28388d9894a0eaa462c36706d6528c24448c19182250c13e88d8918309fc14088c490bb013c2fc857d0a0e1c0c38894ff23923b6c90e8ddb06d60d9c1b2885d2a02541424c83a9094a53ec24488c1020e540aa82c89304fe21daa81c6790e560684a565501919609fc4b754ff809e17e42be8507060e53ec25291c9243a53f61b38365075123062fc94fd243a248413f88c0a9fb247c13f88bea9f71c4408c94fb19420d9c90e81b9037a0b62a7dc5fd0c021c441b593b1243a06e416c4d4183421c9424d84d10a26205c42188190f3603d43308d4104920adaa7cc3e1076153de321866d0a9a008c14c4e7b9cf607ec7c654f587260eaaa79c19b06a153c60dc8216a9df14f42a18604a87b0664a1e8350a9db137c25e54eb81e2067c26b8857287b1eec3df87670ee250f23b9c1530ee6488aa74c1090cf25192a73c0a309e2179406c83ef074a030aa72d3031541538e16a82d3022a0772a70c72501de1354a6354df831a031aa6ec18d0189536e3858711051a534ea6982d8a9b3194443552b98bea17cc388811905b206f49d88ca1090a0d9c95c9253071e0e74054828f004a027c0615251a4d20b6210fc1a128be494424f872b043d520e26b9482a9af0684a5c54d58bca0362908c721033a53128cbc12f242102fe38c8717017e027c0ad809b232d534e0c38324a9a306640779464a46f127ca624d05834234123b4c49f03420424394923701de185c3b48124a99f122c9ec4f7d8cb603c47be54cd8b7a17a2a5cc1092971) (ReplayFast.packedGroup 6 0x369c59c8a2b823249424f7c199093e0aec39594c5166d279e16d8b4916a2273e24f94e08fc7135479f8d8c8f3b1e7415d8b4d10ba2c1a05fc0bf15511e760cc8b31166e1cac91b476996922ccc15dc72b0d3d048e09192fd007e0aec303941f007e0aec13b8281163a2c84091876914922c5c0d28729050209dc956832b162a2c3420989ce8ed30a0413b803f05762c8458e828104ee1ca43ce42bb824600fc13b827f0e063b6c19682db06520aec5568a53162652f40978b0902120a1c09a848b0ed24f645a547698e5e499459a42bb82464bf4091803f0e060cb413b827f0e523b6c16d857d297a0aec3948769149e291ca6b8a4a8ed31ca40cc87690d3e03c4583865f29d11da65988769160915f65548aa50d3e28ca091c03f04ee181c02794cd024637745a985d7007e2d4c59a94630cd203d43f18f7f064e057c4158eaa824715f413b803f05021c0c0918b232516496c26184df162e51f45248b1b033203c49d48131290115f60918703299e15f2428d07b0476404a415c5c704651f8e07f80f51efd15f60918703007e3b6c16d8729009e181ca6682772516496c2619213281e15f4a5e87e3166e2c2ca598a548fc7175c32e914d0c2e4a222bec27704fe181c027857d154a2abc7be8a328247181c01f82770502048c58e941f0c0e2a8403d827705021ca406180a314921e7634f8b16824709dc09182bb893a127c59841238e063b6c16d872904ee09fc0918aa9169a52f458386790212197434c88470f3e0b0ca30832729a2293a091c7031db60b6c394827704fe02fca5e812303ab0684a3494b91615048e59b8b0529c23fcc5258063274902fe5529469155d00fe2fc81d5007e02fc09189fd144e09f4a5889c4824702fc01f81d504fe0a044dc94b113f502fe09192fd017e00fc0ea85f9009e304c5d9827d15ee01ec17e872d239217e44c8921d0bfa1c445f892df033e02b406387e3034a2ddc549810901e2392a10fc0f1099a50f2091c03f0bf20aec09185f90e0600fc05f82bb0f3a09f417e93d92962122c251920115da018c10f479d8bf22eec2fc8bb90bd61c0c38586030e422e6427e81ad015a4f64a588ba10916128c062851f280e196c5d583d90cee4ecc428884710024fbc9e78b81083e382c9254765821619dc24e82f729590aee05f803f03aa17e42fe804f0e22304c4c8898f182a2ecc390921d04fa0bf40cf8af706a21eec425872117e24b7c32d94b7276619e460294a516ed02fe05f92fd009e4724140803f03aa24fc90e8bb504fe2b342fe8711173e127439480ad00f61f8c0638b5b032e52ea092cd870d3902fe140827f007e075438180bf24b62b340d280ad2735048ea588dda817f013c0ea803f04fe0a0405f812329622b4a091c04f03aa00fc13f8281017e02b438194b10bae0aec34940bfa39217f43888bb514d624fc5668bb7173e066490e849d01e2196c26b8d9110be218c3b3877102a605bc092812305d6018c3f18b5a807f07542fc8703007e02fc3ce8703017e00fc0ea876524b628a23ced25b144d1d9613f80bf065a1c0c193803f03aa180c2f5925b0e52281c4e18e5d145627bc27e934f0bae1aa44f391770d9102fe2fc803f017e26bc0ea8a27145a284c32f80f725fa013ca668ab0817f1c0c05f832904fe3b6c16d803f03aa4bf451489ad138628444f7934f0cbe03dc09789e7056a0a1c3ce87970ee21e7c3d48d25062605ac11e814e817f013c2fc94cd007e075407f882b017e26c450a80f70ec902fe0ea803f009e17e4a66882b04fe52c44d09493017e26f2415c9ad1cba02fc508476f945a28bc32e804f299a26bc50980bf81ee2ac201fc1d50bf21c0c01f80bf1826496c2fc81d5007e02fc60992fd0bf22a64077804f299a180660c8bf70cc22ac205fc03f03aa1c0c300925b239202b438181a723c20b6c193832d04fe17ac57c8995182e2e349a787230d522de49ba8c0700f602fa300c601007e30d407f92fd0ecb17e402794cd0bf252c42be8f668c03075401f827f25da2be209ac0ef0212066409294530eca091c3cc82b0807f0754415803f0ede1c0c0d391e1065a17e43008603009e26444c78bd9243a13f419f8b77269e15f47a28af7238a06fc038807702690cfe38181a723c20b6c084833e807f20ac2fc803f25fa2b5a01fc1d50bf220ac54980ef25da07542fc882b0e063b6c16d804f0afa2bdc0df803f17e24b7c9179383024d2176390885c95af013ca668ea71c0e2ac607f86691e1a09247bf4a3981de03d452c49e1893a52b242ec199093a03c432d94e890571c0c76d882b1472180438194bd208920ae3818edb14721c0c05681d50bf217f402794bd0afa20ac07f885b23f6484c7b98f471ba520ae38194bd03563b6c16d80ad0bf220ac2fc93ad033209fc07787290e321c5c07f8ae30cbe369c5758119032a45841318ab10dca43c2415d3ad01de013ca668f688ff70664975479b8d4e49d23b7c70324b51d7e17582fd16b9087e085943483ab17e42fe871110ba02b410f81d5145a1d7c4fe827d138a01ec3f180c713d2069417394fb135e3bc42698a128ebf17e410f81d5145a2174027870303563b6c8f3807b00e201dc2be89c5060e06fc09a832d0652099e4d789f1025e50fc50941d5843e02b442e85f90bfa1c4413381d51772376c399807b0ff62df48de8109018e)) (q (ReplayFast.packedGroup 6 0x2d2c10f8b34948f1c0c76d82db166a066426b80f1148e2d2c9f3852109be2d1409881530ed620246b284a31679291e07884d70e4a126ca63479d817e226495980bf1132148424593e709861c0c76d82db035600fc027930f09be1e7452a8a4b149a1c8432d86a70d96217c42594b70cf2291c40f8ad28f3b02fc44c93e7281e484c0d5803f0be64e5c07790f10cba197c59b40bf807e02fc3ce92f728dd1e7605f803f0f3a293c13e85e501b2539c2d78a32949f539c524479d817e179406c859125fa00fc3ce85af28e11e760cc85e50e161c0c395849f0f3a0bf41a88ef10f76130c42586eb0ca21a6a3cecb170d3f1cac17b869e817f00fc05f946f0f3a4c0c529479d96a62c84177879d1696148424594eb16691e7659a849b05de53aa0abc17f29b902fe0ab803f017e4f9c98784c309be29545248a4b149a1c840cf94770cb61a9c63240bf82ae00fc3ce80bf1616522a3cec03f149e4c0ca3840bf82ae00fc027879d04fa0bf405f946916111e762f9870b11ca239ca3e8b171492494c0d280a3272e34c406280c30152087c58692e5064a01e414682df28d1087e3548d8a82af00fc0ab8a9b27ce148424584c309be1e745918b37168e1cb417e821e8f3b06643908ab1162e2cbca3b81310f7e1ee43b888430f3a0552558c721033203c432d89ef290a2c6a54dcb1d169a2cc44f7c2fd13dd055e01f815716460bf415d8b3695270f6c25c415783321cac24f84d50a2620843e09477102e1db4a3e8b1726e203c4125815694bb13549e98a5d0f62092c3b8928e94c32734097943f13a529769e98a35a2fe4fa2515c2f728d127be24e94ea93cf4acc44c48d381de0664390865d29d12266469803f04a20ca441587031db606ac19f81d511320ca419682730e0652f451f8abd01de08944f38ae291a700fc12887031db606ac19f81d511320ca441587031db60b6c1968273297a234c51a822528da28ec4f3c0ff0cbe3bd487882490dca3c7a469c273057603bc55d822501fe232677a85e504923c7a19fc251065a075413981230e063b6c16d8329067e2bdc5498b8b297a08940978b77050e1d549e68312918b13dc72a888a8d8702bc9cd433f86521c0c76d82db065a09cc19f849f0e5606843618679021252b454189ef17111b0e52e82bb16d50cfe3818edb05b652f452082bb15c9094619f803f03aa09443818edb03561b0c44cc30700f616bca3a47738d4e133c09887728d871c0c76d82db035617d4139804f0e2252f457d88d111a6197492986c3064e20ac55e822515c619a446246c395f61c8432e8337147e0a340cc80ef1b4e28ac575433f84a2075413981230e062bdc0d594bd16ee0ac419f84fd255a2f62158c12315ad094615881d50e063b6c12883370d864c0c18346c3807e048c0ea82b10d86094419b882b04e6013c38194bd11322b0c112866915d2524c462cfb101ea091c878815f1da522663818edb05b651a4a5e849f034219744f384c70cd22aec46588c915c208949298ce1094a41d2128c03f02461b0c3818edb05b6127c39581a104e6013c2f58327113209445308679021252b45434251a8d2127c39581a109ee0d0432e89e714b219e408488c529d21a649ea8789104a211c031825093cf1974395948e91331c0c19381ab0bea17cca5e889911362ac2361c7030bd61b0c193882b009e53340518eaa8d873b6c16d849f0e56068427b827306822a6c520865d297a297433c8109118a53a434c93d50f122064412884700c6144c128c6c30f3e030c9df8755012e095c151825085630754139803f0e063b6c16d82bb05611e9604b8cf08f3b092c9c442b182921c0c19b8edb05b6127c39581a10e1603bca6294c70986132457494bd05622fba2bec36b27be2632158c3c9028a4f7c96d92e283ab0754196803f0afa293c0cc82f701de1e74583810906522c44a30812f1a4a1e943d087710f32053c12382b08f3b00fc2be81d5065a293c0778703297a0ca4554882b037e2cc407f865f1dea43c411f86e51e1515f60ea832d007e0684395849f0afa0bdc3ce8a470cf20424a568a4a8f3b0754196803f0afa048c528804f0bea17cc3818711297a0ca44158a33037e06ac17b889d093e068452580ff0cbe03d464590f1020e53dc928457d85ee1e7401f812303aa15f415d849f0e5603bca6384c313cd27be09782870269279e24f872b03422c14a7485e529b11e7601f812303aa15f4a1587688afb0cb43818edb297a0b6c194882b0ed21cac077857c8ecb1d9477a457d8afa03fc0df8ef50bca1d9611f8f0a83ab00fc091879d13ce17dc3818edb05b617ac0ea8b4d149e2c9c390832709fa2c4419e86a90eca2c1ca308ce48ecb013c01f81230f3a279c0ea8a4f03561c0ca5e8aa9037e2d3432e85f50cd22cc424e89ee83ab00fc3ce87031db60b6c395849f0eca0c1c0ea8b0896174c0c52a4b09a606292a3b2c03f02461e744f3870303563b6c16d804f297a1d92569c5f50be6227c44e8337156315349cb926929b51d9639581a10bea02fc3348ab1166e29543b28b3f24d24ae2558c49f0bea51a432e8a4b037e27be93492b9094a40224f3c7031db60b6c5a48b5128d22cca3cec7031db6048c01f89e713de0b6c01f879c93df17d40cc81490e0606ac76d82db009e1c44a5e833713de23f447f8b4d24a61c84077865d051a) (q (ReplayFast.packedGroup 6 0xc1410c4a1d89aa4d0a4fbc7190e2e037ca1c49d58282468a43dc1ad253521c639883508edf06849ea4401a6fe28ba19fc76f08020cfc4388493143910063b78401181621ea3b7c76f067e21c424989f704f6275219fc49f092e0cfa3b7c40110f612543b74a5388ee0eb2527c585072529367eb8f0a948f291c30b86111d31291e74b86131d390a5e3218296947302bc2054a2b8e561cb45d949f18e5a4c4a4f3c0ab00c1277e7bd86170c2645624e5c1a3139527365d9917316ed272e0ce81a1134d24f639794c6919305fc7a0487b90f628b2300c5310c0122660788ba090f727fc13d89dc90e3289c4fd827b13b1217666a8d9890a338d4a4c47f982fe537a3cec9fb033229aa3b7cb3d04f62eb219fc33f16710566a79932d02b11a7e06d91668c0314cc30245f58ab6360a0a7c19b29e64cb40a741358e321c2c38b8703026910066098bb504f62d2a19fcc0504f62ea2044c7190e2e021e044808703290ac6071831d0525099e7418e7283ab171c11a4171812206520b3c273163104d691681e0817f16bc110403f807e02fc09a8167255605c20b3c03f017e04d40ea8703025652f40b392fd0256013ca6682b113be099c4e542b1809e5334095827713d228bc133c6790e42197438181ab1db60b6c3c9851f0916130c90992151092210c367823f04923ec42e38ec882cf02fc01f8135025607540b3832904ce0cb44d18a6113b1099e095832d04ee099c51341d5945a09dc4ee41678e0602fc01f8135025652f42f58167064e07544ed89df13b227344e587290cba175c27b8ffc83ab0d0413b89e9144e28bc4f88679050e13dc39582250d521fe20b3c04f026a533438180bf007e04ac76d82db056207542a185c70cce059c309827710a219744ef42b18562276c4ef89d91a7a268a158c277144e28bc4d792df242107560278135299a02fc01f812b03564e5c837816704ee2764361841313a1059e05f876f026b02fc01f804f0e0617d42f98135136606ac76d81d502ce4f9c2909269272e122c18382b1067e494ca6d8401065a1384251869f04e6268c4e989cd13ae18044ea469f934226fc4de89b71382180633b80f7239510069878336867f21e41398874856321ec139887682cf00fc05f813528f207544d987031db606ac2f985f50e2249a418381670652179406c82b102320b648fc848507363282158c4a529121264128c4931419059e38180bf007e04d44d98edb03aa51e4183804f035617cc9cb85f524d20b6c2fb87190e161c5c3888251064e028c95c8d310186031475584a500a2063405491ad07260b6405180c300ee0ea443883dd02cd0946027871104a20cdc08c94db05b206f49d8854d06ce3282128c04f066e536c444849304a209cc43c887b0a9909464d09211139107564ee8273138d04d697b803f009e1a7a091c17d268102fe0ea80bf04e6048c01f8251026a2a844f38afc826b4c0c0ea80bf04ea048c01f82b1026a2ee4a0f8a6d17420aec5d94135856209440ea81230e063b6ca5e833f05b60ca454c8b7d171e2fdc609812f050e126c09a42b1a5fa09460ea80bf04ea048c01f870304a2507c19c8bbb17722e84a34925b176509463818edb05b6075409182b104a2304c60c8d4117ed0ac6381925b009e0754a66812305622a64077860085630ac40eac0bf04e600fc38181d50f3a2174a378edb065a0b6c580930f08022be242ed3030f39207e011802125ca494a3cec1d50be602fc139803f01fe30d43ce92f728de06ac9cb832915820894464479d83aa30d407f85f3017e09cc01f804f0cd21a7ca378b0115ce06ac330939721e11a7e33485f70e0601ec2d780c3043603640dc83e10142027476883b1075a12941b38477071e494c6748bd3051e00920eac1d529ce1a7a3b9c11927620b6234fc77303aa02fc13a8273007e1e7498b8a3725fa1a7ca38479da5ee07523b9c9e703a9059e0d28d3102cd07560ea85f3017e09cc01f8773035622649f39397281e484c987879d16762a1a3cec7210a42122c3818edb27ce484c26181ab0be64e5c16d804f0e160cdc32e90f10f3a1744367885f0f46207c7b981890649207e0de82850eaa28e440f828d1136494a3cec0d90b2251ca3b9c1d5017e09d401f877329164c0c53847738e06516c19c803f0ee64c0c98b4773867200fc9818a2b28e11a3e24f849d173d07560ea93e7098606b401f85f3272e17dc05f82730e0643eca0792130ee63a94a5e84df03320d043478bc516de2fbc27e80a7021203bc9ac468f81e21a3a3b9c52127ce1c0c909848b04e64f5c3b984df0f391dce0cc80ef0ee51e7676d82db15c252f44698b668ed30bac42e41d584a2066405f8275007e013c38581d5176e24f449f9471173e1c8426b865b24a603c4a428baf05ee369c5d4842f0b5e01ec06c80c307c62a4a0eac275093e1a7c5d282f7242102fe05f803f02461da45288b4f0e06496c0ea94e48ed302fc091803f0f3a2d4497e8123007e02fc5a781d50ed20bf458f479d817e048c01f8b33024600fc05f8b4f0e42066438184d713de03c432d8b1f290a22645a184df251502fe01f879d017e291c1968a53065203bc415804f120e241492987031db606ac2fa871125fa17945a580d9166a03fc24d8eff094a16bc1cd830724d252aa523c79d017e00fc5a98a4714a60c9c9878b1328c6) (ReplayFast.packedGroup 6 0x360627e84f90b6a0eda626cc4d1b02394a626c4fd09ee313479bc7d51be71fa420b4c4d9be631347998dd509fa13ec79b4df39e6637547a68f590fca1d147998dd51ed20e646f94f6989fa13eca0a4f599e6637546c08f4d874a394a7a3c08107713cde1cb8f369e8b183c20a4d8189fa13dc20a86171b013d0606e80249e7f128c5e34f3d8e76146279bcdf300920e02799cd171e3f13f427b8c5f1e171f1c77ec7e7082d3a7627e84f71d393b8e2da83bc9bb70e5c6ed482b905650a48ca46c383561b0a769cf9f048e08ec7694ec9a2d607826c3cec9055e0a9479e42098412361a76ec683090d3b46191938e9d933bf41538fcc9d8f191c14a46498c9225d432f899e8c93198432e89728c8b1924322871c9d4b11842278ffe9d3b317c359841490271074359c7e90f9118de31f863d0e39182e359832489571a9c26586c684bf029c12f40cf8e66068c1aa87bb109619dc34e87bf103a145c74a810b1d3a0bf433b8733034613dc19d84130c2e182c69a83550f761edc3b387ff1046311472193cf0c6e12ac067804910253a7617e873303464c049da8617267d3a6e33b84970d393a661c3920f1d2f06342074e95821619dc39683550f761d9c3ff884b188a4f3c22986989c87042c24b931a9c0f0e1c9d1461f8df2187a036cfcf1f3901ae036800100d5380e1778e4283eb380c703820103ea3e0a749c5c1079d3a0e2c4871c9cfb524c73e4e7f84d600947b6805304dd39f65738661160139ce0f281f9205d32be2b58caf0bd139c61b483650a8a14dc2f483e49b93190421b4bc589da33ba5dbcdc9178a2eda61acc352146435c2338f329cdf118c84f4e638a6214ec2f44e03a12e380c7da4e5da146431c2288f32957716fc2f4416982d605a455d43178f761edc3d187a9062e0b0a2d2c70b0dfe169431345ab823234a48d58e0b27c516962d285ab0d5903ce07980089aa71cbc0ce8d529cb3098c0ee4a6989a613145344a8f89a613145474d85898a3612670ceab19c1161e2e38586982b158c60a470782c21c1a5bbc5d116ed28ae3948a2a9cab1ac4873475585d61d52725c68725f1382e2c6937a9a93044c6a44e07a04a079c7e24e0383d6406a128c25112e52c8e2ec91b306dd09665918bf284a309641284ce1a2f6338476382411db9377696490269bb70f4451c4dc9976e116c22e8f389b4f3cdc84282a721b91dce3b991aa9b23104c5e1849f1401363624b8bda9b17459478a845d08863dc26c3cfc1219a07ac8104b9d973e299c2648b9c9a83104c4f94bad9f8243441578f3083bb014c0ee480f89b2203c3e44b45975a2d1491f4cd59372498c5634c35986a3ce42308f26986b119423190a692e325c466a44ad8e5e12b48f74c29986a30a410181e9208d32966528b4c9a7b12545d54c198e5e4a0c30e4ba998322ea2674c49515d914563978e030a29339650f89bd15ce127c57145878b0e3722671c0f1287933868bd82431d8d25c64b88fa9048a3ae266ad0731dda09048034ca590822c9a645d29d10822d1a637c085284531960f48066986b39f473781eb1d3530a680581f71f2525b64b689490826259a60cd45523b24d8a603c1ff1ced082e1058c071ce2398c0fa8e6a980f301c10081e71cfd301e6038e948417306410581f303fe3e5260ccc191f0e07dc7f14c19840607a48174c158ab615548074c0b8aae15742b1912c83bb161c0ee4c0783d639e22b0d20d0ac2158c853447f88fe1302602cc0508ce11448834c05a1fa114c87a4bd3a0b2090c8674bc5a1a2119c7984bb7a14e428422f8f2697532edc7478ba91ccd2ede5db926f1f052ede10181e920492ebe74782011ccd2eb691f845308ce427a5d4c20303d639da1ddc7dd07752e9621080f11ec92e667488e6704863a025c7d0c10486415a5c6c59715ad2c4e0cd8b1292bb287c4ae497184864b420eac26303a925764b88967092625725c5c84d005a4d425c4cb89224a44bc222912097132e24221845b22a92e268ad844f229d27de0de89f696fb0124023901c96f3158c72c4a998c9a2a625bbc55b23f92dd69c082491dd2091c9c04b719f7a093476b4b6fa182415c1218fbc96cf3f1482e824321b12d7e82882431f6d2d567dc824320a526b62e393968f3b26b43ce4ab78f1636d24e5c12f192126c617594e8934b26944d8468fa70e1a3c55b479d93961e7256bc72d15ae0d524d2c2fd13492d4e7b7844f1eb1226644c8a6c96a33b647e0824120b1261e45a84c9130d2d363988354956f2adc4fd4b478e6218725a2d2071e5d2cfe0dc821c967b48f42894b3b81e230a259cc1a30e66145c8ea9296964f1cc430d4b2397ca125450a4b1f8782102a589c7310c36210494e4b1184b24954128c25114212c3604e944e96170d9c1b283aa935b272c0cf819b1359297ea4086cc9363297c17289b096131614a244abb957634923d3c33d0cf20b8c14386fd0f4e1ecc583cd25062f05bc18b4aeb8cb61264268937895af30ac34d4ad3a3f23282561c4d72549273e17b89ce9577338c3d04a35946a4c523b0c7611061056607781589563185c309915e93a30bf44e84a9b8346145a4fbc9f70049034639586770926034254cc0e70879071e0e3919c952719e417389f08a3f05f428f4a7183524672530c0ff1eed01861c5806094ab1c2c3889486934b269c17389a4945f)))) (q (q (ReplayFast.packedGroup 6 0x13942f44c39989a119c0008f1f196e17a406e84e50871309e63d8f451bf1307e6108059183e1f7a402cc711e8a376202cc41b1842313402c8805183f31342a98c1e900b3134610841b00b2164427e84fb1ace36e478587e50fde383c6df847719ba324a02cc3d7100a371c2258dbf08ca32c406e84fd09f613dc20b87e50e8a3da46dc847727fa10e429e83c1073a2f240d680c100b20e4a402c55308c2320c0188f4d06e5106e6108c4d100a309c1eb841b1872370c2308e329873154c64c84571b8d309e2a98c2719321f7e63687df1b7920162a983e307b6201464c8dc708ae37ca402c5530b2213f427c8dc31bfa38cc2308c9306de4aa43e287d107720efc03e8d711a95106e6108c4d0aa6106c60f8dc28837308462685531932333420d8804984f370c63f8f451bf930866478efd07c20f4c6108c7f1bfa1f7e6138f330fbd308678587e50e8a1f4461c8c27184130e61d184fb1e6e30e2610c3a309f63084a00839518e13cdea0083951bb12f1e27e84f909f613dc4b28c9f2552466c5e384a317a13bf66478e3b09fa13dc1ca8ded1e6e3da2647cc4d09fa13dc7ac8f6d08ae39141ef83d1191e3bf47044f6d9eb2313427e84f7199a20143f48c4f08293d661f083dd07a6313427e84f71eb2115c6418e011dfb309c77e87de9eb331346f9c4fd09ee33346f988049e8f330422f8e32997b115c2328cbc9ca71fa43ea43b38766394a7a2c031184e1f741b94f1f88b6119c2278d609dc731c4610839d18fd3a9663a8e011bf21c1c65b4d618a8617046fc8dd91bfa4ff465b441b8fd2358427e84f70c2e106a1dfc4fd09f202142dd83be9b0313f427c84fb09ee2ff41c38bd09afb1cdc9ec429b81360a6a419c2030c1e13f427b84150fce1fb4419882f0b42166c32e85250bb135be27e84f71b02105468bc7e70fbd333627d84f71999313e30b8d7c985f15dc7b4868d0e8a463a000c379000118ce3e88ee2829b128c6774001829a00043198c2f07ae36f2617cce70aca30bc6e64633829a000427e84f71ba218cc62787e51a2e1052627c7d11b021f5e1ec8dbc8c6700046e88c6d08530934673414d800205346e685651ba2339c1248d60829b00046268dc709fa13ec27b814d1b861a3422b84a1100a1fa43eb414d9b8e13f427c84fb09ee05346df8633089610a43f887e70faf105430b8d60829b371c6278d730a6a13f427d814d1ed236e423b8cdd086d053629a874d1ba20f6c63684f909ee1f5c40884db029a35bc6584d7399ce36f4617cd6109fa13e427b8617082a1f943f687d1105e0edc2928c2e989f14d46e38ce708ca32c49fe8db90aee313a6b7c53527fa36e46b3c57719ce313e7b48745105230bc6b0474d89fa13dc30786c5082a36fc3f287eb0e8a20447b483751b72119422b8cb127fa370a000cc4d0002313c3a64d6389fa13ec1f28cdd87822ef2651c4fd09ee3d123a6c54f09fa13e427b8cfd0f8a1f1c3a287d10fce3da420a874d0c2e0ecc1dc800300fa021466e8d630a9e009c64c8d6f1ae614d429993fd08ee10dc9548237055e328a66ec4fd09ee153c67e87c70fce105430b8cdc99fb317c1b784611a0d1d363a68ced1d3a185c6b1474d8a9e32646b38f471e3e3d64752874d19f93d6601b8e9d004e185c6b74f479a023a7430b8d729acf33cc74e86171acd3c7e23b85350a6210dc914801907820e4a627c001189a14d42a78f1f189e00c464c802706e61f143a287d11ed2309c67e8ced19e6340425b8c5788ee10da627cc4d0a9e313c227874d9c1e1d343e5836e989f3c7c62b83e3189d395e3ea87450fc21f141dc800306e5313e62680011e3e315c26185350a9e13f427d84f71cae3da464c8c4f08ce0ddc3e387e7082a183c7158e3b1bda11dc21b8d9d89be2f8264cc4fb09ee116c346836f1b3a1282627c5350a9e13f427b8c4f06de1f1c3f38c989caf153c27e84f909ee1f543a287e90fc21f1420a83730c1e000c1dc8e52989f14d427e84f7189e326620a860f1c56332471d93fd1bd9313e29a854f09fa13e43f287e70fa21f1c1b980030772395c62783d91bf24ff46ec4c2789fa13e47a34001989a000464c8565184e3d363e38f338fce3c2e27e84f7082d395e1ec8cb6989331ec6288c7127fa31fa613c54f109a31246138037240932662a78c43193239042308c1e9933153c01680271c4e14d464492391986119c6494c8989fa13e425b8e05109a1f143e88d810772393404083e3191100060008c4c992713f427c84fb09ee2efc5ef8be9070e128c1d44c4f88b611847198e1f189e37f21bac4f909ee324a013c44f06e90006000804500aa13f427d84f71e3e105c3f28745070233b2000c53509fa13ec27b8e5708b6119c22780271e3e105c3f287e70e8a1f1c9028001070233b464c8cfd27fa3402013c54f09fa13dc0138f0b06e5395e2a78c1e86eb0dd493c8e0e9ca7391464783d91c11383e27c84fb0c6610a2013c037004e15946894c1f89fa13dc20b86b306dd009e01a8031004e14e429b84f5183e322466180bd0176035c04e80248fe702f462c46c589f213ec319844b0d8a1fcc21446c589f213dc362844b09b1023604680249bab022c0124d178c263582649c6c509b131367998dd509fa13e462687e50fa2394c6498d171e8e383a68bc3d31cae093468b4e5387c2395c6c083d51c1d) (ReplayFast.packedGroup 6 0x401380e1024a0ec41d585811782254c4aa86b50fca12e2092cc4d00b2009c070843909fa13dc5e08135073e049209ac1351c6d049662680e109fa13dc5e08059004e10e427d8bc91a522d8c50387e90d8a2f6c17581248fd713f427b86b107711fa627b84fd178231343f2c3b909ca038228fc3c709ca177c1f2443989fa13dc1d2803d1c6e2f0422b845f088a39046618e2709ce46321e2c5fb0812103c1e5818d1dba15320d4c18908061302070c02709fa13e427d84f701c206a45fe8bd11b020dd62418481031a1c4420741a989f213ec1ba81a90872300a0d4c375004e016462683c503520e1c3f443c58a3e009c070848106ea31341c383c48a3f009c27e84f90e021c448ce81810a3e46545df451f804e0384380919d02fe120c1b386830cfe0dd40008c4d09f20f144b083c286eb009c6be4125893a0492070c02709f213ec07083750a3e35f4601451f89f613e41ba8439989a300432d8bde86eb009c0708059189a13f427c81a9070e2efc1ba80271afa03820d4c79309fa13e421c817f030206a42438711081e2efc5ca8bd5140a29dc078849d0fc910e68ce87010e061cdc2438e97078b13f427c87e9177d04d622d8dcc81c313dc27c8be9004e000462684f709f213f45e88d8127462d0427d8bfd1a522dcc4c1836b078a10e40c680e12316045c207843d06f604d41d5916300762bc40e18f1088733b7490787110cfe10241e1c3c30a99009e62684f909ee147c3f580270871201e204840b0e220f460c68488804f0f4402c8c4d100e264c013840908161c2c0c484c09327201c1e88c0908120f444038c09183e13944c94c098fd60164626839b072a0e746e68c430abe11846448e409327201c3f5851f0002313427d84f71326265e3308c0893270dac21785fb1326196c4cb4c2189ca307e204840b0e164d4a5e3c4b909761c2c9af4a5581460f9a419c14525e1201e28f87eb189a13dc27e865f17b5201627284b88fd7147c1e880010fd613f427c84f71782259c5f4896b070e1f7c52a842f0bf51fae28f84fb09ee2f822bfca8b179d147e2518c4d09f213ec28f8c010cbe0efa28fc4a307a2313428f8a8b09fa13ec2bf451f8e6e147a3f4c4fd09f20dd228fc4e10a3e39523efc409232a11dc1c881890d6a130235cca5508111ad635a86b90a9913662fb919487a313f427d84d907821f7c5e683d100b21fac72084d9078213ec3ef84fd09ee2f2442d8b93091631343f48bbc8fd713641e084fb0fbe13f41e884f71792216c5c9848b00b231345e683a1177a280c36287e48fd313ec27e846514061f9617e81248fbf1f7c26c83c109fa13dc2518bda8fbf13641e08c4d09fa13dc251865f17811b1623384651b8d13661e884d90d89049637d816d02ee1bc409247d787b6030a3a6c0af081d1b1627d84f909ee2ff442d8ba7091601646268c01077e13e427b84fb17fa1bec0bb86f10cb6300c2778a19151203c417e91a50d390f4662684f909f613dc1e886c517fa13ac5ef8c030cb63002362c4fd09f613dc26f83c1179115fe5de8bcd0cb62f3a013c395073a0e6c6218dcd1c4e00b42af802687a30f4426ccc4d09f213dc2518be90873197c607442985b6106e17591af16e50f4662684fd09ee137c27283c117820ee63308bdc8767004c01080fc86ef15fc33f854c86eb2f5432d8bd680b30dd41dc8c4d00b20ddc1d98c6d0fae183c6b743b386ea313402c837708510dd61d9839506e90ee61d98375072a313402c83771b8e313402c83770d8a36fc3a6864d1b120a9467343b3989a01641bb860f09fa13dc1d983b91b710ece02c860f06ea31342a984fd09ee0e8c20a87e50e8a3da4619883319d90dd6626805906ee183c27e84f7076635bc1ba841b07a20ee67b483b90fa90f466dc83d11bb10dd630784fd09ee10543f287eb0e8a20447b4837508ae378220dc5531c6630bc6f243b98fd210521d9cc4d00b20ddc307855309fa13dc1d984150fd6201c666845707720e6420d8c3f1066341a20dcc4d00b2183c1d984fd09ee10541bb8d6f0fd6201c1dc83df07a233cc1268c748773333422f84571b8e503c65843b3989a01641bb8dc30aa60e6461e88331a010dde3078553194635bc64c87e50fce1d143e38f6906ee0dbc902884d08c2113c0188ee31d4a0f6467e4059989a154c61080591ba2326471d841b08c2119c2278e45199238ac21c84771bda3da43a283b90f8a38241b98031076510e606e8439096e1c1c1f4441b8aa6374464c8e3b09f613dc1b787c50e8a1fbc7b48e0f1bda38ac23b83bf1b3a358a1dfc4f909f62f7a02ccc2100b2106c1df83db1ae50efe1ed83e3091631342a9800109fa13e427b87df06de1f143e587c70e8a1fbc40887e71ed2383c20a8607077e380426c86c10bd235841578cf2877f13f427b8c4d0aa61f7c1b787c70fce105430387cb10221f143e8800109f20edc1df85b3178e17a46a786c109b11f7e2a9846108ce113c7008cc11c460ee47b48de527fa150c1ce8bc7187e353c42687dd077d0ee627e84f91cad016620d8c21189a154c27e84f900b20f9c60f87df184e20147b487d50e8a1f843e28373000600c41dc8c74984f31342a9844f184e122c27e84f706fa11dc61c8607082a1f9c3e38373109a00c47714c39989a154c2278c2708ce000461c8f4518a2312406e85430872)) (q (ReplayFast.packedGroup 6 0x1bc427d8ba7180210d40ed4381804e0dfc39f87370e7604d41c084fb09f22ffc6008ba71806000432886fb0de2286421a83b30b221a5c42987c1274d0ece27d84f9076612745ef43b38002194437d816d0de238dc34c861718610e0601380010c821c0c38081a886ff04d40008641004e1c0c38084f909f613dc5fe81a9870e02ca09ac0010c82009c38186ff078210240d4919481670f44207402780020dfc09a8641004e0e1c40340278166009c27c84f707822fa209ac37f0166009c27b83c3070204d44b383b30bf60f043ef43b389ee02cc0138001077e0f0c2b5856724362fc41e080010ad615bc26186510dee05cc0b684f709ce13941f48a8117ea025c1d9413586fe000409a856f0ace4cca09ac37f07860e04059802709ea13dc4b3813487030dac1b483670d7104d62fd8381078a1ad42a683cb232a064409a871c878702cc01384f909ee2fa21dfc4f9004e13dc0598be906fe0f041c38c1e86ff02cc27d84f7004e2f82059c0b3094646740bf8181254502ce0138a8b077d009e013837f079a13bc1e183cd06fe13ac01380b306fe0f342038428886b13e427d8ba705fa2862214c85b09f205dc37884fb15162e9ca5a8a18880f13e427d848b093a14642708a18880b313c72643cd8cd200021e1c4f909f62a2c54443b98c7e190468d43b3a6ba48621bfc0010cd213e427b84fb004e2ff400084e509f213dc27d8bfd0d620f04a2b8641178d02ce01380b318810566309860f1af102ce01380b281c30bbc0ac40b389f213ec5458c00804f009c0c080b301c20dfc1c8c4f909ee303a070c4f70de205dc0b684f90df600040598391070e0ecc00086fb09f205b40bb86f109ee28840708c9719410ece328856f0ace0ea41d6848b00c6288417b935a8723009c0c0837f894646721bac35518561a5a09ac70908fa06a2059c0b307824d12059c711004e0634203848908620004320836b080a307c05b80b30312345469d81350cca00942b7856707d200e41d64027804e0e1c58f41358a72152c332412589ae4d5c5614027a54e04d4013848b0002194437d84f902da05dc37884f706d2128c1c381251306303c510840f153217ec2b78567075a018c214935a826b009c00086fb09f205b40bb86f109ee1904092c4a3070e28846078ca101c32dcc17589e0804f0004013934701c219041c3837481c31c441c3941080b30da41e14027a3021c2c0138187078211fc20540278e22483a000c02701c2049491a8135024a038401380590002313427e87010dfe38d41bf839119de146c0be817f097e12f48218487085e0e3c21a8439079a0e5c1d983b8886b25244b0439181c2137c092438b8e061c0474c43818a7a15041c883c4826b049407084fd09f604d45458bcc826b04940708027189a13f427d81350702196c1c58519233a13840c09181179d0e2e62683810cb6049407084fd09f61cdc2bf438189fa13ec5de837f824a2a2c0704135824a03840138703246904960928135070e0dfc626865f188104d60928c4d004e038409a837f087213ec27b840908161c440c6920f1842265a1bfc12509f613dc1c0837f024a009c27d84f708690dfe09280e1004e000427d84f706d60e2c09284fb09ee0e0209ac12501c2009c00084fb09ee04d41bf838106ca13ec27b838b97c210bc4b383c486ff13ec27b8027024a016409a8c4d06fe0e2c1cb843586ea2f821c5c4fb09ee0ebc1c0c38717c10dfe27e84fb09ee0e641d293a31c6e37a47138e0f0fe21f4c401837f234212842b98d330d224b2c1078db0826b0e046268001004e038409283c1026a01641c583b9072e10242058711031a02cc05b920f024a0d94070800109f613dc4bc85fb086a0dec01243b99c6e117c661438b87820d9427d84f7008603741dc8c1f070e0e2c4bc80250d6a0f221dcc0dd0086139c0814381989a038409283c100b22f1c1c084451bb6389a1c0c125004e01646ed8e36826b049407083890bfe0f04204412581c2009c62684fd09f613dc5e48125026a1b145e083810fd6410c3f2818707be12fa1c0c13515e20e5c27e84f70002016401380e109f62f244a98955024a1b145e08c4d09f21ad44c9842f0a9a16cc1dc8de1187a0e046fe43b989fa13dc0708c4d024a2f0422b87d5077230fa3eac4fd09ee000402c802701c213ec5e4895312aa04d43628bc1189a115c35a8993085e15342d98af1072e13e43f48e011bca0e0602483810faa1f841db43b989ee13f427283b917b92bc627e84f700b2009c07081350d8a2f046268e371c0a115c72083dd09ca39345ee85d71add264e260818709060e5c71b84451c4d1b1627e84f70d8a2f0209fc13f00491b1609a812509fa13dc4aa895309f62f24070802700b2000462686c51c6e0ebc222838f071a0f3471346c5800204d41ea812509fa13dc4aa895309f62f2407080270d8a10bc3f28961878e15323f2c4fb09ee13f45e488c920851b1600080e1026a0e5c27e84f712aa254c27d8bc9004e12041e38376879b10c421784b70a9a0f340128043197a3d1a09ac4f709fa03840138c4d178204d421cc43908b6115c2228dc7096e36fa21ccdc3089e118470f84b71c650ee627e84f70cc22f0209ac4fd09ee31345e083b909f613dc27e8bc901c204d44a98955004e04941d583b10b020004217851f0a9904d627e84f7189a) (q (ReplayFast.packedGroup 6 0x5d60d5841325362802036c9bd037e0bd44f685970e52274c2f782730f121e14425878b0f5209746da83190626029450086f3050a1a5c415806c82ab043c39c94bd137a274c1398329037e18ac2ed82331f35043e0d5841b13560d0c442888713c6043c50b873902aa284c76d80ff06520b6c4f6812f050e0c4c3d687af0f461e3c9b48a0d0a060b1416182c102ea041c0e0925f13a605c40e189bd142a10e4222871d0d0619fc81a86270b220a54143904d20c609240369494888b17ac01f825c88731b542d242c593c619e450a41558356043c50b873923c2278c0aa89ed050e106c4d5812f06261ebc3c7830700f61b0c8f38a0113a609dc6da4155821e0ca450b410f88d210e4509872313c606ac20d89ab0686221444385d7088a09fc13b89bd13a602b450a803f0cf20b8c019865d04de27b40e0942d0d9e217c3d182c502d605bc087815513aa1e92234c41b13561354234873f1421111622289e288d3130c26a928b1421111620d86c1142a111407f86690cba00cc79c906113da0a8c18d9086888b2854360865d0cd23f2221cc6c1083610e419b80ff142a19a432e8f3920c20c6c84382a31f9110e621a80ad011a17e4056826f0e7a18b493d91e6886b1cf44e98273137a00fc977410f820e043c6cf81948837106c50a44298a623c5a20dc32d142e106c4f18033064e27b220dc41b065a285c32e86690e42069c8f0835b064e1cf450889ed142613dc19e86a90bae1b244308843107610a44de934f13a617bc13b88670c361a2c84d442985ea09fc84d441b865a285c32e8669060226f40df8fc904e621bc4e9440784fe3f220b8c231011e05c20f3c1e703d23a1a202cc0720350f4638587170e06349c8ef41738bae1c8c32e81730d350f3654c8ca0879710849e743c587ce3a4c1f743c38bae34421dfcd8721c60a8c7ad43bb85f64fda1dcca2d05f22ee21c8c53b0a6616c2159c3f305650e0629f85370b610dfe2a085390b610dd68d5918286c70a0c5c643178c6a209a18ac52d0a4e0c542cc86530caa2c8a18ac52d105e20b43e6883506de195c2ec4177a5020f920b4cd0902d205dca068e4682d305a46a8823b1aed0ace1dd8c5e82d3392415985c31aee091c642816912c90ace7238177849235da0b4c31b06c50436392932281f327140778a4080670b8c14386a90e4219741ba879710b20acc36480330f5a090c18a40338cba1aa4390828705c60dd442c86c90ba21b2c2618679108e1a5c2a885910f2e0ad490a845909160acc019831702d2215c15c87a305821d5469281eb0af205dc08687a70bd6182407c838107222e7c1bf8a26872307042c88a0b145d0e061c08a0b137103e622c84d501f21d842cd438195ee2b341bfc73d0c4d05a6171828702d10dd63cf87a9160d05f626a819d26f105ce424884f108620ec36486f50c3505b6265886c82b313349aa414388421984265846910da20243fb413582fe4782092c6ef0dda108423884b30167202c3fe408d83564e6a013c19d2529000627e8001004e13e404680b309f63cfa000c08d091602cc01380010ca21bec27e816d02ee1bc427d84df10b6128c5de8b93179a280c17e83750d3229d44298d230f8221c45e5408d81660004046812509be050c2b7851b02fa4c4409a4125800202cc01386f709fa13e40b9816d0de205645df865109d613b40928bd6811b02cc01380010ca21bdc27e84f902e605b4378808d02b20dfc5eb8bbf09da049653b812514090dfe27580b282b306a4059408d816600040ac85370a7215ac2b38381072205f40bf83b90a3204d438086ff097e0dfc218848707de0ec41c7808c8773137c0594391872202ca1c0c0b307020e4626f851a870300040ac8567004e13f405983910762018c3c98a6509f629d432886fb02da05dc378817d13520e048d589a514f64d6c24e8a72870313ec0598391004e13f453a843109be00040ac856701660ea41d880550ad614e429b85190dfe12fc04683ee86ff02cc0a180270002194437b84fd02e605b437884fb179e280c0928bbc82b302cc1c88143004e000437b84fd02e605b437884fb02b20dfc1c08a748723138c6774381979e2ef4328812514050dfe000863d0c8218fc0598485030e53b20acc0b30702050e39b84e10a3104d625e86ff0a3102ce27d84f709fa009c5e4813514f202cc00086fb02da05dc3788bdb178219ac3288643140e05641ba413f828604fa046c03901190dd6078849d28c9056616d82eb235e2d8a09ac02709fa13e427b8bd109ce000401384fd09f213dc5e880b3077219aa059c0010ade15ac2b380b31c9a37446898c4f1d3902ce000856702b2009c000856b0ace13f427b80d917b1009e059802700024d8436c86688167009c059873f026a0dfc1ba84a308690dd601380b30e7e04d41bf838b086902ce013837f026a13e427b84fb17fa0b6c3818701070e02cc5108a99083504d6013870309f213ec27b813517fa076e1c3874c826b0dfc27d80270e7613e40ed8bff0e7e2e9c1ba8001026a15ac2b38404826b009c39b81350703199400043758002194437d816d0de2183c309837486ff0dfc27c84fb18010dfe1c881db804e128c1c541a9835a146a09ac0270e061c0400086510c8204d41bf873f0702122c0d481da87670ecc17e82e713c90ece4fc82eb16b1076e37d84f902da) (ReplayFast.packedGroup 6 0x5ec2aa8009073e0c547fd903f0af207142cd8247062e51020e2c82f0f9a071418bc14b20dd0c562aa80090c2209247c685790b3620bc3e6823f1f4a052c6cb8eb483db0e7c1ce89df019a05ec0f69007048e3bb40a5934a83db1554004839d0492092c7c88eb91b6e095c0a58fa883a7052c69541c58aaa365c774417b873205ec0e2906b02963b941238fee838b0e640bd823b1fdd05ee1cc824904964ee41cc8eb1029706ec02a836700723752066c39f1b260e7c03e805506ce00e40a58025037603320a5c08b019b0924064c23b20f1023e03d8ae480fb0e7c807805506ce08fc6c98fad0072022c0dd802480130e7c1cc86f11b5600240258c15073a082403e808f03ca03241b787c70fce184c06c841d0a0e4ad2064c44308ba40049fd8f08811f01f41cf8009009609247ca407d873e07f40f883990de20e74104807d08ba11542938ef280fb0e7c1cc86f11b5600240258c1506de1f2441a81f103fa0e74104807d1f32184c047852d0bb21b04334408f873e0e643788dab0012012c60a836f0f9220d43e387e70f8a1fbc06481f103fa0e74104807d1f3200140e982070c26000402a8367049608fc20e84191d523e0428585090072022c0dd8f93004a02f4373816501960f6419b80bb0dde0c3418d93af0b6a0fd47c28f8f0bb20a24215867d085901f60f8800503a607f4309805506ce116c346831506de1f2c3e388370e921f9c2ac86630b323e4c3608573049608fc20c8ea91f020fc401c8165011606ec1c98337004a02f408980bb2649012e02581f103fa3e5a025d00f03ca4122004c399073a0e7c00482090de2110c22a845b009607c40f290012016316c808404b809607f4820904718b6412a025cf991f1e316c7c9400983c60e741cf8055041236ac37b83bd03da07c434d804b007200247d6825704fe447405e83e306ce402c28d850911fa51c45a48359013a51ac2ee862d004a1c4421985a480130d9c02a80390376022c012839f1a1a00248dc86fb0941012e1de81f10dee0e7c1cc86f11b560e741048ebd00620dc43e387e70096402c284827f0839012e1de81f1073e1bdc75e823d1f5a06ec025800f00761d82025c3bd03e20e7c37b8dab07321bc475e803106e21f143e7875d0dd21f1c3f3835d00020e74104805506ce15d4012807d013209fc11e8149083210747d6850b0a1a170c049808f0dde0fdc1fa8789009603ec784404b99763f540648d0b0366052c0668743009607140bd83168f1309bc8c3804f29990c5e6858cbb04663f5418682890c720c5a2bac3bd03e20e7c37b8ebd003a15d40f8823d1f5a1d866b886fb863650345654575803a1ba475e8163047a0ce47d691fb27310ef61cf83990de21bdc1ce83bd0411149ea078f92877b3e542aa836f0f8e1f9c3a487cb106e1f3c3ae87c50fa236ac30b8cd10002174420c841d0a0e142c2848f930dd20f8c1eb8ea90dde00c404083f5013205241de8f9918b60cdc41984f2877b1a342cc85250a4e15d41de947b0cc51bde1cf83990de236ac1ce820903fa079462f87c70fce09fc123841d1d8614241f190468de702f406b46f18de23e240f88fec8de307f40f290368ddf1bbc0fe81e520751bbe7fa81f11f151b660f88ebc8d9f40b412b906488670d9c1c6811308651b16885902d0aaa36da219c4850866153235cc0310aaa15e467b469b8d2e3e1c0f88fe28d2f07f473946919fbe0b0c77d468b90260dba32bc79315ed195603689f48c7f1c04388862c8c7b3fdc30b90048c3f081c0fc90048c13091c7f045ffa3f246ba094c497021604a472145a58bee293a2bfc0ad04dd136605784d889c7179431544a18b86259223fc687279511a684382a31e710efe1df8ff086eb0dd4819445f8c8212dc21e4459839a09ba222c4cf1b5910e656991ae886b140c98f441b815a37da203c0ff18690f462eb8c188627046434391af05b2073418542c5815e4a8c1c388c907560f5451c42c380763d02160c7290f761ef4425883b0c3e1a72112c22508ca11648044225a01a117c80141758e4e04c42678c9082ab0c2c16b406d942a01b411181ab08360d0c0aa80ad24fe44748cc80ff14261c0c01f91e102ea26f418381bf0b2e0b1c77b8fc51f660f440e1c2a71f9105d60aa81ab00da088c05691990e06478488e820f23cd055603689d3044a27b450a8329142e19a432e846902ea10d40aa82431f9105561948a1708d219a450a865d21ae01b40aa90dc82eb285c50985d704ee437486b815587c63b7c1208fc8826f398c926410f8e7a3b6a036c06d142a19a40368a170cba04dc4e981ab021e478439e8a130bae09dc86e90610b864e5a087c13713a6043c18089bd04e64df209bc06d142e043c9a78a150cd219744de81bf142e11a42038a13259a4032036c10f0e7252f44de806d037e0ca40aa803f0bfa04dc7cd4155a97a06ac8f089bd037e106c07f80ad068609bc8cc82cd058e47ec69089651da214cc2a1871d0cd6034664d82291a3101b60878739297a26f44e98273035601b40df89ad1f3501b650a810f0e7252f44de89d304e6106c4d58155142617bc2cb806d0a0213fc9838a0f142213246a9406d942a0554509810f0e7252f44de859713a617bc139841b13560d0c19489ed01fe04bc17a81bf25fa28440ce806d049e025c0ba8d5301a2132450692c3141d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27141038afd11aa0df41b381ab0e723b6c0629431060e4f74094842b15d9043600185e50112497c1cf803f261651bc044925f073e00fc98589b329160e742909471021a134498b410d893e068400185d10cba043203ec003011202ec296939d08be00241ce839f007e01f455085210c5a1cd4a45947128de26cc24f8df70ab20b6c2b8827526fe28ca2b8c0890012273c51b4559811200241cc839d073e0bdc36786c521ed01f601f845f011200241ce839f0f264c2c4e28afd15ee1cac22f808900120e7c01f930b073a000c05d852d06864e7404b806306fa068424f8559065a290407c943108463bfc6d281291a8a01f22acc08900122bfc4e780a31481117e044850d08bd14b601f826e88bf181c044800900060e741cf92ab04ee117c556849f0c7a08ec123852d0c2e3b9c9ce906c8a5b3bac9ce90708a4f398c1c9450d807e15fa285c38d096f1a1c3b9442d8cc2126c21644859eee3c141528f42888748742a685c3233110b6268810c881b1cd419c41138932044a18bcea701ee26ba12bca8317422fc49bf8bf8844b2bdc57289c516762902044c36700aa06e4a0d858d240601dc03d91831c1602b404d8003073a022411281ab1db647ec38183db2532466c12b837481374c9c0d28195018a026c8c4422580f6382c0568003073a08940d6851b07c60312112c0ff00aa0e7c1ce800300ee01ec04483391c16071405691830b1a480ca0d81b906ce00fc94c8225004a46246b8813d1b4206548d782d50dbe02f4340862d0a9a0c5c14d90de862f0a6c30f943305023034751429ba7d609fc6724225a306382c2c6822b01264d9c20685ff06e9074e1128f04811301542c6920300f6464470580ad28360224001801d007e4a646b8813d032a06ac18541c58b7a170c94c4113937a127c573408980f6382c03b80550b1a480c0dc8367004a00fc94c8d21012610348fd839d00f6460c8d58e0b06ce015403b81b9004a163416d8003015a480ca0d839f00c64a64111822b04ae06b40d28113038a022413e82810e6651744e24089811209fc3978cd5146d02262e8836714da27f45c081d317762e8404486e91675074e39284d5146907160a58bb304fe2b320a5c27d05022bda089d26d0e6a0cd2044c025053603f203ec15f0de6459a027ced106b21c72001c04f20de2dd40a5807b02260d2403e839d015a02f400181c10b1a464442a8195275e04f49b38374809f01ec089834900fa12dc1cf80d9073a01541b38077015a000c2c69191009e0e1c3019367232a49f40498025027a1fcc8fd887b22f2364c30b808904fa27f469e8bb2811307146748af6809f044c05680030b1a01f403d919100ee12dc1cc805506ce013c01281d325323aac05e8088809f01ec1ce8113015a000c1ba903300aa1634901807d19960d241cc93af017a338418b85cd07d1000e08984b7073a0154001936d04de1c4452785fd009e10ca089c07d073e0e740898009085a01ec06c844308bf09dc55087931551110e4ef82770ae24aaa216c07d00f60c1c03d839d00fa044c001842b00120b6c1cf80d906fa018c4e28aed040e04a457e442b88fe086607391aa840f067c0d08657159d044e1078e0a80fb01ec1ce807d070e044c1ba9183235e039c70584b700aa0d9c8fc8077004a08ac0bdc03f2531044e03e8113073e0e740048e4b01b20b7c242917515fa0dc40e2407d822612dc1cf80d9073a01541b3807d0012000c10c8011003a05ec979858907264db4550417b81b20b7c2429175277501f6819807d233601ec705407d82260e7c06c839d00f601f44ef842d0c3e1f6203ed03300f6382c93e809307e212dc1cf839908be036402a8367085601f48ba93eb0a0e05ec7ec8fdd082a1f9c3e3836f0f86110c348417ba2ea07f487c9103222200dc20a86b3240901f610381f9073e374c7fc83991fda117c06c93eb0a0e10543f387c702f601f2215d18300aa12dc1cf80d9073a0d9c9dd8dd322ea10ac012918905523d9c06d82d519ca1c049ec44b783720084001448581b2277c97a842c82f7365c1b787c31d7a110c784817b0e0e400222fcc0b182a3fbc2a88fec88b73f741249104885b44341248fe0885700ec1cf8dd3085645d2089c39d0f260d0c1b3807700f606ac76d87010e061c1439c81130372382c8c180ad23f64a6469094470295044e03d8077073e03641ce83670012000c00e802125e60ef46e989df22ea3394089848501ba10ae1548f66877b01ec03181c515fa2bdc57f8ab3034219e408482eb0cba4f521b8c49d15c907b60f682e105ba27f218bc38723560fbc1f484b726310c5634789de84af4ebc0a580c483db27a41778b5c838b01ec4e2417b888611547ff80dd1e0d03362e683e480070024066817b0aaa071430b83150492092c18b836f001203340bd81c5062a092c2aa82490c2e07b422a80031d763e4c0a58db704ae3eaa001c17b03da116c22e8443038a0c5400480cd0aaa185c124824b062e481400183711d523b0475b8e9f0af2117c9fa859b1d66129c319882886e305ec0f6845d062a09240a5823f28123bd218bc7c70e9208fc2cd85791d52052c7c04315819a071430b817b0aaa002418a8f970af2166c41787cd1b2e3afc0a58faf04ae36da18ac0cd038a185c0bd85550012317c3e38749048e08ec2cd85791d8a052c80b41c5819a) (ReplayFast.packedGroup 6 0x1dcc444897f093a257a1c0c48f07021234383448f87021c1c3cb80970986122c247877509be1e4c275898b024a267c4b9813103364b746b2448f8702123c383446d916611b4497438189160d9c71a87110e021e5c1b283e307520eac315807b07011c1e3a88707295e0492383c7770f5e260438384eb12f51ebe45785450a7e14dc2a48889033e1e5c04b84c30e4e03823cfc49b0f3d1c1e28385490a6e151429f848d0e0e257a3d6c33b0682006c47f47ab930a20cc49747a58bda17bc4aa80b911fd1e5e3cb8773891e1dca3cbc7a50f2d156624e85588f4b0d9c245836b02ae120a2acc55912d51e7e24c88948f2f257c2a485370a8a14fc444849d12fd1e3e9c5932d274d1dde4af85490a6e151429f8889093613b44bd477589da22e2247c497091e221a3b9c895092225ca246c48d12d61d862ac8886891b1234248888e8ea3152429b85450a7e257c4bd87078936222237dc5ef12ad1bde35387270d951bce9a58bd31f811bc63788ecd048e4162378c23b04823b6221dc0370ac6319c21d46c5803623ca34bc3f31b2e1f74654462780460054081461f854a43422ffc5ef0bda256405c89068b4b0d941b58f15224e14567bb845122a1138e2c8862683eb248c6508980821b04340fa420f8e72138a092c6c5127e13dc10789470036239c1a0836506d21b1c49a80a70c3e17fc37788a5033a145409283e91272025c2d289370d2e2202377c59b003e0d94278863381460f12092c5ff0c66205409245ff841e251c00f86c70b3624ec362893f06ca130c26485ff07890496362893f11021254085861f041e251c2cd893b0a26049449b46338d8e187c00d88e7126a029c362893f09ee0d0431987508c3f083c4a3859b127604c4099861f11491b1e1b3836914711b1610792fd128d187e195892484a3179412844118916362a107c4110ba20d941b483e9041e17fe05188a48aeb198436344118aea187c49f872509ee083c45284110036239c1a0836506d2028c1f384c30d9a216441185ff12891a6e1b2836914a9187e10788a50d8215c6276857084a30d941b483e4841f104400d88e7068225142ff87210aea094449f820f0c3e219c3d593d28c67042c440461f89f213f449d8a8b1269083e10781991101083e208836b06d22494419893b0262251439085ff0036239c1a0857509f21bf410787750b4a24e4a6089368b4b0d9c1b58ca1121e0424440441186d20dac354841084a315d44a287210bfe006c473834106d20dac27b819d09aa09442898815103a209c9f784108aeb006c473836706d217ac2f884091269094624f8880841f006c473836706d2029c51c8934828f0d9c1b485748037106c0a3801b067105ce45188bb0066228200dd2ed0046005407d85490a6e006c056817304de14fc0ef866706ce0dac650929906d20cdc4198365041e1a6c30f85a50916362c128461f8c3e18cc45d45a5866e05cc94c820f0d36006c056826f0a7e077c8fd8097035602e41a485a50e7a355496691b126160b34191816923591a6e0d580ad069213fc8da45a5870214dc2a4866706d60da441986630d36169436286ef132a4f044c546ef8dde0d9c1b489551332197485846ef8846009c467888d02de0bd470d469b933a26444cd8893139e22da2d2c31b18d1083e0d5853f015a05cc13791910036077c6aa835b06ce0dac65084a5070253f20b9c0ad0356005438b83490c5217e404687031db60e0401f82db0a6e15241b2836706d6199c5a283a9091625d44b7897302e6232c4b7859712e5051e20d85a50b360ca400f8545046e4a6438b80ad25f61ce476d81ab0692008c29f8147032a464410780c68b4b169420d88a525fa24fc264819d0d3602e449a85158ba20d941b385e5128617b420985151832164446086d980f60eb234dd2fd126e1a6c04b893f08362294269819d06ca0da41f284e5127611bc3b688171aae2512367c36506d20fb605184f107d91b1645d889b116e152429b88b90702199c2cb865d21b51ace446883310fd1a6e1b2836907d11a5e3bb93308d230d9c1b58109021619f648e8ca112f5198e33189950e5e266a331c7290e56264232bc033123918ce31989988c7b228465088ae8c6713244c6461f8c3e133c26a89848c3f22cc26388b08c23184426b84d512d5184645684d1116517fe1b3836b0cf219dc4878ca1127117de04b83e88b7b03dc33094828b4b24ec2cdc36906d61ac4402458989ce15ca05cc6030171104649286a7106624ea05cc36706d202e420845758bee10222b9c13b26dd15c69878e708ab3127c4b9452d86ce0dac084810b08bd149e2e883e488bf2454650895e820b288c8fc80e302090efe097819d0e56124c4458819102a205c42587a90eda47040a9829f054e4eca1dec3d7232908e63598418840f13540ce92728253172c1918238821b1a5ca1b869a811302240f286d881133b0c0fe8ea880fb361c1df40098b7a16fc38e400381120024001839d00aa0d9c22f807d00ee34c40ab810d11aa14b409483430356031462c93dd040e10ac293420781120024086845f02520e743c9852d077904a6044800908be0434567830b021a117c044800900c60df457e839d138a081c17e812915da14b457f80030ba2392c1de903d035a130c28d452d873a0224004845f021a01dc03e80630a5a14362868aa08a5b)) (q (ReplayFast.packedGroup 6 0x143c25a816b07e611ca236c36706d632843b9801f03ea1c8435485490a6e009c332833d06d2196c236897b0cfa26140b684210f6a44ec89a882707fa1e944aa8147132111b60fa801f0cb60d9c1b58ca105721c8435482e712ee04cc57586cb0346216400d87a9260a18f2173c77303ea007c6c286770cb61c843548aeb0d96068c42c801b27de1b1c47d85f112a107d61f68027003e0d9c1b58975117607d465089810ae226646c28589131907d601383ed11761624013892307da22ec00f84e3133226340fa87290ec107d6173890b08da04cc27c848d03ea0cf437e87b326090b9e0fa80b90036256c17384f10f6e0d440cf889689e313e4246833d104617b43b044e3804e263427c892307da22ec246801f03ea25d419e872b098a138c40a8821104613c43e0857580360b9c40644f188da242a271cd570342225a246c36906d61a843558cad131911b62f885ef12b6051c4ce445f87020d9c1b4836b235225ac545880708121dcc2f5924687db009c0a4830d066d0d4e2cb89f0804f166c013420f8e5a0bf46714159803e0d9c1b5845e804f4bf400f8159041e2614395838106ca0da42f283e90d9e0f9404b88b1098604bc013420f82b2007c1a9867d0bca1aac27c8735061a0cf41b2836907ca0fa426184f1012e083c396846d0ed64b1c411420f86d20d942f283e509e225ac1b58125041e03fc01f86e716890d4e2f2801f07020d941b4835307da22b43ef84c9102e1db41f48097251d0fb62f286ce86a717941b2836907da131400f8d850e56051c2f286ab09f21cd419e838106ce0dac1a98559114e22bc65088a109c6006c44f85f1104620542468d5689c71cac7ab8819102a212c411949f0bd6138a1a9c4c5003e0e040ce85750fbd056600f836706d20dac331815912de26444c48d85098a25f4650892106a617fc00d89030be2201c4ab45ff870217de1738ef086a70d9c1b58d8512fa32844908679067a0e041b488c5116e201c37741598cc605644b1898506a616f6363895086a70e041a988b1033a134c9278575902e1db48cb43538826123c1408381153620843e0835282b3198c19e801f06ce0dac27c86ab02b219f44b587a5104e20043638575123a32844bd8421279e223a2bac4f90cc61e9400f867d10461d8c4b583810aea223c17581090ff515d637788b28a2310848f441598cc6007c1c086c702b217b42f7894d11d63614262801b0d320b9c7ab8d351032183470a41598cc6007c1b3836b02b2104c288857508bf19dc33c845e8aeb1aac27c833d0702208c4628815115a2a6c24745118cc6056420986c70d5613e419e801f070213142878815102e208c3b686ef0ab206748cb425186ca0d9c36c41598d8e0cf400f8381129a361434c8679118a1bbc45341518bda17c4481401f803e241c1288511103620ec40a878b02b2262c0a8899b0bfe1dd4331899507021b1c4ac85750c3a36d42e885d7048a267c9e086cf117115d600f890702a209dc4cd401f8eea14440a88663133617fc128881b1076006c00f82810c39007e0a8899b0a2220843e0801b0bae267c00f8a1b1171007e278801e84a305444cd877504a22652288c775132a25cc0ac898b098a0544331899b0702143c128c4130d8e256200fc159003e0d94363863282b305642c488b882b31dd44ca859b133e0dac1b4883312620544331838106ca06740978a1d0fc617442fb41518eea26544b9836906d60544419859b1262267c354872502b2139c45c819d025e16f20acc775132a05442cd899f0e4a0dac1b4883312620e041b28573117206742938a1c82a3051c3ba899512e60e0400f836506d2262c262815102b2267c39286a7078a0f942e8825110c6207492780a3117109463ba89950e4a15d44b9415984a205464c585490a6e1fac278866b117204c43ba8995033a25cc262814712b20e0431380f702a21dac3b68809102e493c28886ed02b220f43f2c3f30fc905462f2836506d217dc0a847eb8eea262c279899f0a9214dc3328775132a25cc2628381003e15141b2836906d6028c1f485d10fd2006c11a8163168a192476947e98e4a3d5c93893888eef3dac2278f528eeb152429b877527ce13ac26f866513161fa43bb897e8fd31dd498789730702008c00a80fd094616923f2c36506ce3d7c2278f508eef1dd498788b912e6051c4ac84210eee1f8407888948fc30d9c1b4836b1ec23d941f98f5c8eef1dd498786268eeb1f843ba84df131604c4275899f0d4e1ddc3f2819911291f962de89728fc34bf4738436d86da2a6a1dfc4c9077d1f7e395888a8fbb1ce476d41f586ce0dac33b81f48fab3bd478d82a51e411e5e75787968fa7413c7da824321311f36178880c8f570da41b5882327de1a9c3d547af821631123cfc5490a6e151429f836706d619dc33c8889194221f23cbd04f1f6a090476a4459815a116233ec36706d619dc33c867c8eef1c8c390899a8ee713ec27c89768ec34c3c4ce46b386d20dac35947518e7618aa383c5971d351a661b3836b122632844a744478e560e041b3836b0d32111c0fac67903e918f61b3836b11c2328447b455986ce0dac33b86790c7914762f88c8682fb0e040be9379091b0684439438187021d843cf838189160d9c1b5848d090605fc1c08e350e02147444785591329123e1968124891b152429b85450a7e) (ReplayFast.packedGroup 6 0xda41b58807094905b61b3836906d624cc4ad8833100e2634210898082c702e400f865b02e5056605c801f02a215c40be4151817200d4013801f004600541b4836b028e196c4998981112e20cc2b8898d01fa2e9445d4147817200d42a485370cca008c1b2801506d6446c8a1845108921ddc8a584ed01f902e605c86c7129902e64ba836b06d2009c494883312c613e405c814712ea0dac1b48027125220cc4b186a709f2007c3908159006a0e044b584c70286205441087c1104617c447987cd0035051e19d83410d8900d6013801f07020d941b4836b006a24a44ba88330e42258c0a3896b02a222b427983e7012e4f020a8c36b06d220cc4b184c707020d9405183e90ba21fa41938124828f00d44ba8001017315c4456836b06d2009c494883312c604c426786a7003e1c840ac838106ca0d9c443852d033202e44a6814711e6006c17e89f1265650d20a3c3410a3902e60cc852d06ce0da405c840b11e602941a0845e806b152429b8665003e05b40a3815102c607d401a82e709be087c1f9817d06ce0da418c8a3912a10c661b38369084228e44a7421f88a2008c00a8367043d0b9e0a3803508a207d40b1815102da152429b8665004e008c00a836706d20dac27988330d8e249c1f9821f81fa3d7a01ac1f502c605440b685490a6e1994013836706d20dac89a83f3006a13cc4198a39124d00d600f821f028e0d9c0fa85490a6e19941b5913502da0fcc0a8816302fa0dac011801501fa3dc401a8507003e1c841b3913507e638bc261802709be0c6435382e70966202442c84ab240a1f1c3f384150c26432218cc8b101e21aca173c72100020d9c1b481310d4e229c4398559115e10249e785eb2849087e1b381f50a9214dc332836b226a05b41f9817283eb054400f865b028e119c2278023002a05cc07e87e082e70d9c1b48a3912b5058e0a881470a9214dc332802306ca00541b5816302e6112407e924482e7008c00a836b22a6118c07e8f7082c7008c00a836b08c2113c23380fd1edd054634d864909da05b42a485370cca007c1c0836706d20dac0b19151226a0fcc252846b100e05420b1c4e709da051c0b685490a6e199422881630b7a10840fa416386ce0fcc0b18f5e828f05cc0a384e70c92152429b866506ca0dac8918173028e0da41b391150b7a108427681f5803e1b1c0a8c95b0d3225540a88882828f05cc0b685490a6e19941b2836706d20dac2b986492256445489184a912a2051c738417382da152429b8665003e0d941b3836906d605cc0fa821f05ce196c45d857d099a447c889842107e62604403895a85cf0d941b5912b224612a445884d70af9087e2a485370cca009c00f8365126624b432d84cb225507d62a485370cca009c00f836506ce0da41b58833183e24cc493865b222905ce2a485370cca007c0118365002a0dac0b991230cb622ec07e889701e23d520b9c5490a6e1994013836506ce0da41b58173222a07d427988330d8e249a0fac3650a9214dc332817306d20d9c88a8027003e008c00a84df02fa087c21088b101fa07d4359421f86ca152401185370a8a14fc00a88af01fa22240fac0f11eb505f61b3836906d611ac403869912b6229c3b4888282e705b42a485370cca009c00f8023002a0d9c1b4836b0cb6114c4998833131a10844c0880712b603f43f2416d8a9214dc332836506d205b4324911882db152429b866506d20dac0b98649227611240b684e70a9214dc332836b06d2192489d844902da05cc27685490a6e19941b4864902e60dac89d844902da11447b1816106ce44c47068381227a0d941f485d10002007c1b3836906d61294650880702fa1c8410f867d130a07d44aa421f803e1c8410f887d1232068425592711aad087e00f87210002009c33c815111061acc0fac3f90f3612aa0a8c67902a105f61c08999112e248c39581a1136105ce011801506d20dac0b9844f08ce03f47b041738a9214dc3328023002a0da41b5913b08a203f47b1416d86ca0da41b591172272113c89f41438e56143a099c36706d624ac650890c81670bec1b14027804e02cc2b880b303ea007c1f688ad004e0c341c0836706d605cc6508333115e21cc07a814310b6137c45840b383ea1aa41f6801f016622cc45686110cb605f2059c1f5016615cc0b6896b130a132c099416d816615cc0fa801f02da258c2638319006624520b6c01f03ea152429b80270cca0d941b4836b0cb61344922815f07cd05461758d048167130c00f81f50e421aa419e838109ce0c64059815912d6245427b85f70d8e006c092894d11e617c4413881d0a26068403640b38986139c059801f03ea196c0998151043e1e7a0a8c4c302a213dc32d87210d520cf441194c282a305b400d836706d20dac173880702a21bec47542e782da049426186a90e7a196c39083810d96217c42594b705b63b6a0b6c6a903462baa099c1f5003e0c6432b40b3863207d400f838102660b9c4bd867d130a247428880b302d90b9e0fa801f063204cc1738033122d04ce3b9801f03ea1c84354833d070205644b5896312be24543638133129a11cc3df88270be215d44794319803e07d439086a9067a0e041b3836b19421dcc236815912d6258c4af81330d8e253423987b10f7e209c2f888f30036203417d831905b6232c111934c88e7207440087b50a26))) (q (q (ReplayFast.packedGroup 6 0xafa128c54b04a105b609e816c86a31ac4a4b434f9a5e009a1a0c08b1da10cce0008d6a86331d7c4e6431185ee39d2173c72514390b4e1a589a481c3067c07042bf8d02217215ec2e311a50ad63928a5c84a31a046cc423f9a6e46da030c0b700c1087e1f784e7079d07ce00d8f831f6a07cc73341f5815e46520bec1bd0372042408588bf08fe23320b9c72b22d9054e33b8352828f137c42d413586220af415f92468207182c19740fb964e21041a74033930e263a013d1c901f6227409a803311ca040c01388fd24c223ba013c103026a009c128803311ca1cdc275851911de241443c84a305fa3a5447a4103804e122c0818d7d11f9040e081887881f721e401382b501f624040be803311ca094409a834d0f7a20ec10f85d1028e4ac447441478bda104c5a340fb82fa00cc4728251026a0d343dd8767037a06e498788fd0e6623bc24d80f5028e393c47a810901f504d601381f5006623940dd82811d561794480402780662394013813504fa4c0c45e4135806604d447c8035066104d6484823f12121a9c01988e50e4e09448be87b91086488c48240279212094401988e5113a0cd401a88f9099e009c47e81350e76240414083c2826b00cc47288f90262133c0fa82510a9600840dd928b11de10f41698eab1a8e05cc68887bf0f720914126877110863e9c0a9845302690b4e26781310d4e1c9c0dd85d107ba11146888a5f047a091c7d384511f41009e01988e5113a24243938335006a23e409884cf0d4e094410f85d1004e297c3f488650f820d4408f8878843f07d40dd8ce083eb00cc051821f03ea00d419a421f84a200cc47292fd11fa1ccc10f876d0f7205f41a8421f81464bf447e889d012e00cc10f42b589de23f2128c03311ca067c43c41f5921223e405181f5113908fe26588ee843f11bc47c8035065d05ce01988e50e4e05d447c803511c6272c0b984d511f907d601988e50262133c3c7887882fb00cc47282ef10f104d626786f68207126c47740fb88fe237a019c0fb11be21e448282eb02fa040c471828700661d5448487a1065a1e6444e80ef056903ee43c817d0206238c2a581bd0a7206e40dd847f11ea04d416d8301120a22f433b849701f6242433386a90e42485442488430d9206fc7d8823f1f9103ee43c81bd037211fc47a8135120a125c18088bd05b6042c08188e3004206ec00981bf065a227407d80ef1dea3bdc11e8f1c826b06f40dc82d305a21c0409a417d83ea05f448441f583ea0cb444e41f590f224140be89090292194408188e3037a00840dd801305ee03bc07d87d503ea087c77c82871dee237c11f8301149a22f42f2827f1201087e0dd81bd0ca21f54152823b1e4507d60de8f3b054a3bea0bec65d1209040e1948909037a06ec193889d0a96008429c801311de19b408180f70cc243c42348f0c806b051401a4173833645f43db87a9025e4bf448486a9262a05cc6488245261905ce97e890909ae23ba0b6c28b0649058e3958e1682c3160c109923082b3068c20980238bda008a0a8ce9b084a390a0a3c4950f5d050e2928d2c826715e42ab81eb0b3904962b185551f89041e8618f2d055e3ef207ecf1522ca104428a40b9899a135c2698c10806b06f40dd86bd0649009e26a86cc80471cc4635401f8e660db200dc1e70809005600f8035004e005417e80b8802b0dac1b480271066041c01a80fd0342007c395801b070200544568559004633ec6ab4015804e0cac00a4027820e00d407e81a1003e005401383811252228c092859b125a13146ab88190ece3fa401a8015003e0bf42474107803e03f43958035002a009c1c081071252493c2cd8819125a1ffc092926505d60f2c0994125806a009c084810b0265041e1b583691066007c01a80b905fa041c00f803505fa03f41c0896309923bc2083c01f01fa1cac01a801b07020d941b3836b249e2064425926524c6041c0318b0b094a122433893e10d3902e605c801481fb006c00a80350d22009c497801f07020cac45980fd0e5a52d207ec01b002a009c49780b98652049201ac01b111e005400f80350b22094443b859729aa224a01ac887003e005436386ef10e6067400d859b00461e7c32f86948047008c26284d31161008e45984cd1309006e97e80158036050c45d8159017200d42a485370cca008c1b28015112e03f407887770fc1050e0a1801b0ae2266200dc01b0172007c32d81468037006c05c801f0cb61c840a1815909fa00d42a485370cca009c1b3836906d624bc3d6867d10662614255913310b21eac1fe913680370da41b2801b0986149a00dc0b9003e196c01a85490a6e19941c0801b02a2128c8a4401b8172007c32d87210286056427e802707020da41b5892f0f5a19f441989850d4e1b2c42f885910961eaca5b85f111fe0bc400d41438702007c01a80b902c213440a188210f8220644258649004e0da41b587cd024a058c0b6890d106624649bb8327114105b633c82e3296d058e283836706d6328405c85490a6e19941c08023002a129408085a482c3192405c8035004e007c1c0836906d624cc419898d098a050c40c884b088e0bdc44b415982b202e401a85490a6e1994013801f07020d941b4836b02c6446c8a19149089211448a5877702da1c840b9892712aa20cc0a1895109e6205c0b0884307d21744255417386ce) (ReplayFast.packedGroup 6 0x4e2495b927680af016c02b8192836f00ec0db44f589ea13fc7b884611ea913fe224844b1eb513d65a98f788817160c0b0862308160f0c3408194896b0d0c16682cb009e02440c941418d0e04642d5842b004a10940a0819280d301a425a405d80d20172221c069088513b60348ec6801301a4004404f80d2013a04dc069013505c60348170899b01a462e408780d2021a264c0690c8912c60348636895f01a4764447580d2320222bc0691a4d11060348646827301a409c441580d210521ffc069275d0146034805087ef01a4434436f80d248b2188c0691afd08fe03491ac845301a411f41b780d218a206bc06901ad0656034871c832701a40ca418f85b632546628bae83171424407836e819f0bf4067418580a6084c96041778a6a16c20b4c5dd0c5501a6919854d02ee01a40b48d951a06061465f80db1ab250242944185830a38fc1578d0281a315ac0684177850a01a40b48177242608a20c2c069242605a20b5c581072503ce29d92ca81a3170c37285e880d348cc03480d101e6070438b819304de15346ba8d030a7e09240c5939d1c7903460c280d102d50616919817700d215bc2a68cbf272619ba0bbc55901fd05ae03484c30ace19ac2a1817707dd034606886e500d31c1438684c301a21bac03483db1cb503462ac80d10aea4aea068c4ff0a0202e406884c509962a5a068c50109fe02e454884d1151901a62ac806901a205ac0c78185099a06da0b5ce11089605aa0dbc4ff0a02141453b84d317a1063e1f9818f089611042248df51c7e0e546eb416b9bf635a40b5418f831e115c230816b1ad238846ef83951b81063e71881b71be9061627f85010a0a29e42628a7681a303447098d691c3a05ae232857081a3112c70e40698ba2156438284ff030a14042828575257617942b98069150229cc53f8a83095e104c2f683b5173a0ca453180d104fe478451d83010caa0c4454240d1867a141453985ed09fe2a04209872f0a0629f427a88390cee2a12034c5590aea4aec2f285d109fe140c280850501a213240ce8bdf177e15245f5872f0bda13b45ce8329170a0cf4097806907fe1de450740698e5e14042818bdf00d220fc40e932f0a2d01a62808505177e17b439787170c3218740348277038215fc59740d18ab215d495d85e50ba213fc280850517822fa45f884af0bda03441f9816b25fe2e7a0b5c4ff0ab215d495d85e517e20ca45c383f715c606fc67c40d18ba215642ba92bb09fe17945f8850117d212bc2828bc10bda12a40b5818f173a0ca45c380d107ef141427f8bc10bda1c1427a94bd17e62da439487a681a313fc57181bf01a233fa0c7c281162505ae2ac8575257613fc2f28bf10a022fa425784b1095201a40e0857d0a8a306c30a80690382141427f8bc10bda140c5f084f507ee063c413816b100211d22a2c50509fe2f042ac8575257617945f885ed0ba214049708b9d0652151419e8b868afb1c5c0c984ff04ee09bc598454587ee141427f8bc10bda174427a88390e522fca1fbc50309fe2f8433b8bf2831f164428284ff178217b42818be1031e13d4389850107ee18549b28b6905b2357c2a28c228aeb156427f85010aea347c540457589fe140471c45738ab238442b98cf5055e0a9465c869f1b1d15ce65a8c768ae315c46298ccf08c20e84659457188ae32fa2acc1931bed153628184ff04b11526280850526e62efa068c5030a0235a49158dc901a1151671882af19fd08a61148cab199d0ed60d184ec845308a41da453f9aea353411d8d028a6f2bec32e8af88a5b02bc962840e89c3138494542fb85f6165c07d45278bba178c1e144998932274c24f8b348933126424d89dc8227149c0898ae70936271a293c9c315f2127457144b785b6043c16f4493896e382c69440ed8a4e03b45048493140503b624a80ec8a4f2f246c68a068a4b1b0419c45238d624eda28ec47f0609145624b8e608a2341fc86182a51f79143e84d8fb509f30a9483e44e39e723c8c1528ef6850f0a1c0778f228277139c09d84e289ef15942f442599622287c12c405d80ba335a278c72f254113b61408c8a89d7024c2e6823489c7069493544b5864a06541309266896707f42ab802b00921d6461d44ab94ae269c53591f314dd12465b18a9317b5123e9ef83d91065123607a82ef0922042ca28834c88e70274060404380864fe2237c5a10a46167a221c5851d05005600a84428137005404d42c3802a0b0a236c0150d690dde00a8376827f005409f445f802a39fa229c015264d114600a89f6888f0054586443b802a17ea212c01527b9105600a91ce8823005490e440b802a368a204c0151b41101600a925287fb005435643ed802a46221e5c015231501e600a8078804b005401243c3802a1532080c10104763b2a080cfa5047a3ad204acd310129004e010801307860f2c0808ef687970f2c0de83ed03d6420c15290da87db0f2c0dc81bd20320a9481443c381d60f2c0de83c3159607ac0e1c1c31f650f2e2a585390cd50f161519082878706f40dc83c31f320a8c81543c3837a06e415791928703009c12a81bd037215040dd8380877b246c4888413123d0e0616894e3030e1c24192436d86120b7c3cb421f843e0fa21b5c4bd07890da6385862c85cf06741734367889210ea1b2c55b0d2d0d8e05783bc83cf07940f342bf8a96)) (q (ReplayFast.packedGroup 6 0x38640e980ff044a19f2133d41d08d1092e6e982af156108960958c0d05023a9a0e9c0b10daa1b7c2fb81c1000a0b3401f819482cb099c1248e64808702c4550804325a9027e36b86ac80b739440c0824a8087016c11280b109d62a8404b808b068234dca6482310656086c1108305059a065439b86db0dc24b6c0fa809f075e0ec481991ab0086074a04fc0b100b6022c1188341299234dc550821b04420c1416681950dc24b6c36d873703a20ae4195831b061a089427581bb03c6025c05083e5004a0e5406580ff094a31e45658cdf18fa11ac2599401194e185c3ed80290cc61e547868ef90cb20a2202dc0b11542016c96a808b04620c6c64f85430a761a9ca648341068e06ec10d8221059a0ce40ca81a5013e05940af87410c4e109496d81a9094610dc088405b81622a8402d92d48497523429d84ae80b702c4550821b0162327c29d86a71a6e078402d8475067108a61408277162d089605885a4834f1cd40d386d50621069e2fc8255004e0d242ed87350bc21b543428194816305ec31e8303045202c4034c03f001a09540138349015a06ac03b826f06ae3b6c37f8739002e026c19b401783ae09540138349063608ac19083ed00d1003600b800c816318f411483030162069c193920b04aa009c1a4808b02b62594028853b0b8e02b4229826e80970224125804a816302c48fd8228816318f4181800301164e8c1a480bd015a0954013803900e200941ff848f045206dc05880d9007e0c54183826f066e0d6c918831b045a20cc298853d0c8e199c22f84b507460f7c11244b589e60f9222fc27f285606fc7e58fe686af0d5c25a4453813e114a18ac7391fa10c0e8f38229845202c406c42e99fca19947a74229815a37dc114832e8297052c13e8bb114da2ee44fe91451765074e1ca831503a6198a0a5c467029508a618d822905d21a0c97e80b11b262dd430b831327d612948bc42e984521a0c190831b015a02c412a80270692111c0c980bd05d21c44a4d42e98c7a4bf4056826f016a075c185860b198a0a6c07f84a5062a03e433842298c7a02c4181822905be0ada114c63d01421a0c056803f04de460c191822b045a0c6c97e80b106921b1c9d18229017a117c18884150c8e0ffc36d86e10536123c17484848d8f18f434192fd060633140a580970162460c1d683df07aa4aa418189eb0d8d089667289df04491b1e8ba84668b17505c5dc4467938a2bcc520914515f902c636386d50dbe170c31e85e708ce0ca46b88017016200fc12a80270692065413786850b16077a233c0ad1bee0cbc18d86c70c7a170c2f292fd0bce1b9436a86df04aa009c1a4803f0a1a06541b786850786119c21a91f10536129424246c989aa4ffa363c683015a1e24131930b015a1e2404883490d0606ac0c9863d04aa009c8f38e632462111c062468388360ce20a5c14b1599119e1b781de88c7118c23390768b1f118c27a407589ea119c92240198cfa3c0c11d824900ea41ea006c00d0031141621a8683078512162428505293a40221c6c38d0b1d10b60d0842c83232d6c0c88bb48d8b366c94c46b5a5ca0c9435d83c28d534bf4191832104560c6c1a486a90dc213940ca8479086d1aa635484a48d670ffc91446ad8dc206521d9c42307651aae3fc80e88d53095401383cb01d211dc21883e52746356a353c32102b60cd234fcba114260b945b5469b97e62fec26a8a848d332a742688a948d2f29a41408a8e8d0b1a1434083c28d2b11b4348c13f097d19f651e87648ce33dd41248f048cdf12c4335466da1fe09247ed466585464382331cbf71506284c5f8914517d50c6651383191825074e0e98249062a4ad48ab915b08ca3dd218ac2810629074e6e992b503a5193e050802480f301e403a84f480f34554897914121e60d9c8ae407588ce1194894406f8afe1c2c388806f00ea02b412a8027069243a405e807908a20ffc32746619f5a08f475e465b8de23ae411e8fa8824f127407a81268caf1ba419c463d80f618f2324c195064a1104344464784aa009c1a4823707961912048c321012235c2322c321032518f68f390308c6f3a9c18b806c85d711ec0ca419185d627ea0c1c1830322031a319c27514a1186630c812a856b2afc5558a4115ee0ad457f461983da0a0430c462985ee0bbc234461988d209dc30c4627838200140c983ed095d1876523811b1ecd18661758b028c2b04f40c9445383be114c1f681928033006422f46119752086c6e980f88c1b156c11c884c8c170c4c67581de80d704743e191f700d5123e04585cd244a123c1e745ff9ca610622fdc07b154115562aa8cf68bef506461245f1835603122f1c2c7283117260238579186d16f624f94708b4b4e7496a8aa088d32c8413b8bb8838711a40e142ad85520ab47e4449189222e5a169c2d314c916868a38ff7049242f2117c28b045e00922cfcb7516e243022cdc13f0979162636a8456887f006421f458588da12e22bec2a9055a40222bac7010e2218aa234c2af08d115ce5aa90ae8ae33f0c82d824321a915be15b8559a77a42622a6c09d004905a62f981688a9341bc5b74101a5d2025c08085459f7a090482b453f8b920f3a294c46d097d145e7e08f3105464202282c485055e0a8c8764503818a34c407484248a0304f40124111822203a227fc37710a1133e0988723099e) (q (ReplayFast.packedGroup 6 0xf941f584c30dce027c23c819108b619b460282d31de207b46a089fc85a70c64248861307e644020f6cef10b16104c49e8a6483231e740f6828103221cbc28988170eda0dbc255841305a508961ab80cd008616b4251839b0742169c0f1812b0796084411280ff0c52397c7a58f4916f23bea1e5c35703b20a24095809d011e02841e5848b012e085c4f382db004a35241e183390a3e10ae0e98de70576198a066d445008602841ab809d019a08442158d29060910ae047838f076700942158304819b060c0508123008616b404e809706ae023c10b81c1019a34a442883ab0e120f541ef84bf07d610cc0f0c5a103c20a043099157221a1a5c0c841e183da0c645479108819b00fc021808f014202741e583b3072e0e3c012821903c24a641a08311019a0ddc116832e88674ad4140868e87d7010c2c8866305022e7c5d1865511ba2d5a066c433013e0332188c335062208b41bb4219843246ba1d9c5811db9032638480c886df0ecc9478b8286af16bc02141718c8a05c2048d3990122334c0548192856b05b421242478dca15ac119c0090bd1023e0138277011d076692c828104ee2c7207cc5cb046503262e7868481630274428408f804e09d44a040898d7a4e12025c04b20ce08ec7f2404b84924c72021c043016201ec04480d90bf6012c196832903560d0c058808f008602c405d81b7280602c4064867d01f209cc4ed80ef14a104e6694829a811f33840ab8170809704e402180b10bf617c4054808900e201ec6708b751b2613ac663861707d20fac02583a3011e484ca0785f726122bf209cc043017602c42fd81ab068601ec11e808900ee01c4051809d004a035c09c835b02220cdc0ec813d021a064c2fb83cb06ae50ac5768aff148203e43648af683e30ad40f882770bae2aba09cc043047a04441834089808601ec01f80890dbe04e4985803f0112010c03d86df02721b541a1819503560c5411e85e70bbe1a1211ec02704ee09cc46a4139816218b45504089808601ec058808902720d0c0d5810f1db60d6c73187010dfe4b2c08685f7047a055c2f882d701524e6412381010f2e185c8b88afc847b16942e8804300f6000c03b8071016202ec9ce83e1013a028c1d48025091607c40fec13d0326037c19241f1856a09dc1b74139808601ec03b80b115420d3c1b48e1902ae0ce419881a5027202a4212939902da0db2044c03f08be4c2c22f835903560d0c01f804300f601dc03880b11cc64b2c2d28307022203140549399048e0404044861715fa2bfc32e8ed309624e42088c1ab068602ec223809d014604440c94089848e02240fe81f1047a3e022d2c5470a7217a2280c52b04fe198a22fc04300f60c2a191d3990201017602e839284670c8c11942478cc208ec1238ece8087030c051804301b2030c02185e50086117c058939d08f70cdc0d593ed013a028409183692616031c192881f0156119e0de802488bf37ac021444381b2060c09185e506d20ce422f821b0e7a06ac18143698dfe0da21c6c4790949092ea0c821a8087010c061413b82761afa088c501066d010e05080a3008606ac12587f9018e0444175cedb0e021ce4a6582d5066e0a2c21241118086092c22f80a3024606ac1a187f918b202c41ac8111257a4f64945833701fe128c1ef83e3075a1784064867d20662ea407c41118496010c1ac845f0356031c05580a10146048c1a187f918b200fc058811117520bac1c683930a764f6c2218c9f1bc60c7c19b86d5019203e433e438d894a0eba175c1ab018e02ac05080a302460d0c3fc8c590d0e11fc0ca838d037a0c7c8fc8141066e328417586d10d5e0e5423d41118496010c22f81ab018e02ac05080a30246027404b80b10372331c70582c7084a0eb41d783e1019203fc25281110cfa10c4305445f860208821b7ca9f155e28cc1738aa8819315246e986130c2e03221abc0b104ee16947b3424b86de028c091804303560d0c07f83df10b60f541f0809d012e02c41ab873906520c541a882310436152433e83030da2092a1abc36f0146010c0d580ff07be216c1ea83e1012e0cdc33492a908be3b6c1108cc50e3e044c1ab846715ed117e07f809700860d0c0588359060e086c22f85490cfa092e125860b862e198a302cb4914a22d0c5a7914513b50d5e058827706ae268c4eb93c113b112d60778a4a88f71ce41a1809d0a460eb41d883cf23ba11ec04f83e48847198c13b8b3114962cd42118b2e896709dc331436f81620dbc02184b509662ea4194809d04624bf419681ab0686048c3fc83ad0762316417585490bee03fc29580f50cf90bae39c83430daa177c221860505d647722fbd2ab138912d6051833706de12cc25a80430142028c09180b10bc2010c5d483071db61bfc1928de30cfa184407c82a922e917861a181ab0142028c09183ad00ba0ec404e81bb193e0c6c012853b23ba11dc07f86aa896b028c2598ba906de02c49ce8caf01fe12d407c8277255616960778a32896b39f487844b386de010c0d583430162076423ac12300ad117e1a0832106050dbe058821b28320eb21abc61d22e9074e140827703a611a458e84231635010e0588aa100864b52188c03f0e820652186c709063e0b62181c36f095d08a61148ba104ea2cca144c1d30c6629b20e9c28104ee2922021c0a301622a8410d80430442) (ReplayFast.packedGroup 6 0x4b04012830d02d901a6051804300d2005c004804b00df0c1c0d583430c42188c9ce856507c60f842f28169066e084c2d1926900de0e9c3fc8123061a08fc03ec2c9064901be42d80a1060e124c12c80ff00de01c408881bd090901be8ee83aa80d3012c01f88448097005c00cc0090615005e0218017021e00241c88edb0e0606ac1a18019015a1b141378d21046e160c190819327a201a48f340198146010c00b8009021e1f7409b8391193e3b6c380823d06b6006401c8003074e1bcc058829a8033010c00b8009021e1f7409b8391193e012c76d86ff06b6048c0b282050bee01bc090910f064a07c200bc0a3002e010c2b280090032492428640199bd6005e08d80190012010c03e8039017a01c40bd83410a1a160c0ef80170722259203ec1230236006400480a1013a01f494c911d00960594385832f040a0c9420493c280fb027408f81d50086160c05080192402046c004834f072208dc18d807d02ce02d48d780250536037425280430b0616c42b48567012e0eac2d08375255e052c140827f0c262e245634167a3b6077a03ec09d0086046c0048391046e0c6c08f85830b6215a42b3853503aa02843fc80192402048c1a7833919be31f403e80b5235e009414d80e90d52121203ec0430b0600242d885670ad201f42a781df05be0114174919f1b060924309827d11323bea08fc0090a1a046e00c840d236101e603c827d02cd01e65538275159101be021867d0096046c08f83a7269500660048aa1014637ac01f800900de2a82004d2d50e1e002200ac7290d39002696a801503da0d640048e25014600640048357002a00fc02181ed042215fc18083590686027403c867d0682013c64f84570a86128c34440798c6e09dc03c84b500d901e607a80f7134500660048793002900260518019002a00fc021835703da08541ed85a7042215fc180835903c601e4091804307424e742b28097007e0d0c1f18009066e1b9436a85df06a206542458043094a108c1bb847909ea009c13b83168013010c1d0839b0916159401f834306524aa410985e915760024324847908d6108c27a8f031e260c5c11d827708c61e048344079802a07b41ac803f0686006403c83370daa065437286e900860d5c10a83db0b4e159404b83e10bbe048c1d584bf23ba11f41bb80fd0966009a03cc019002a00fc021835703da08541ed82110afe4e742b2830106b2025c1a1832904262aec09183e307c24a4419291c701fa108c331827709322cc200cc0a3003100ce2af856316ee404a00cc015068600fc0f683590602076400c83370086169c2d6866f042215fc1ab807920de06ac10a80c70ff2048c29684ed05b6025c050848b002a00fc1a18523044a009c1de820f04ee042445a80331c3508961fe8425032a0e340744019802a07b40218301007e08442bf835703b201e41ac821505b606ac1a183290426169c2d6852d02461fe4043804320de0e842458097007e08940de91c7063e11041e185cf07b20f1c00c8422844b022419286b70d7614fc1e183e5004e0ef410784c304ee042470d88b48427159c258866680f3122c1ac8097007e0d0c02183410116013c64f940309d60c6c19084570a66150c19486670d120e8423c84c109e6108c781824900f1076601f804303da08442bf81d928064d2c1ab804303da08540b2867d023a00fc108857f256a09dc24c89d883b30054194835703da0c040218215007e06ac09180c703b2059433e934b023a02842d385ad041e109497286b50786471c18f85cf07b20f54333801900d9083e01382771121076600a804303da0ca41ab803f042215fc64f831b09d212140ec92b483db00540f68043269e00fc2bf816123cd07b603d80a3002a06ac02182170686048c3fc80c7019a028417541d984ee12640e9cb3113b212745a5412b9ada02e45f440cd8b0612ba047c0a31bd501be31587351c31005696a8043019a15941ab808f02560d2405681c50bd21b7c37286d508ae00540e9821300dd074e1ab808f008603342b2812b038a17a436f83490daa115c37483db015a0054945919b07c200fc2bf843520662362095c07b06ae033402185a70256122c1ed8123012e010c2b2808f07c6028c29481d325fa38620e9c1d91bde074c3028275282d04ae1ab80cd1bde00fc095808f07c60f6c05080a3013a0f840fa83ab03520a240ec81ed05b60aec11441ed842e017c819941904320092066c0cd25a907861d283e882a3098c10b40cd80f6028ca228151019a129208dc1650096046c33e41918bae133a0a8c0a30142025c0668357011e010c01f85a70b5a06440a8857f039a073c0e0821103da0f541ef82590d2a07841f541ed8382025c1d5903323364abc1ec83eb04b207820a8c043019a00fc2d38191013a028c050809706ae04ac144833f03b205449a582db0c320d042758217057e07d481983ab07be515c0e98de704ce198c547820e832306b40d4852d018e0f7c05594f482a30a240958097067e07649a58341193e13ac2a1815107be515c215415183b2010c2c883ab07ca0df42618ef108d228ac0a88bab04ee2c62066d30325aa01ec06640078586001c1ff40cd86ae023c050809d012e010c2c880cd0916169c2d684a307360e8401f81830f3a1d34112857f253207340e781c104220d0401283111a920f0c91d822d0a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b247c141c59026365a0d3c0370af207ac2aa41678aae00ac0b341a183ee17220b4c9bb15b60bf45624167840637c2006c2392409000600480011f8e00341cf80bf02ce382c9d591b11b8a10320b3c009000200341cb839f214a3a4481380ed8ac607a4994404587e6106468b8c6e801b002400090af02ce15d48608d39001a0e941d087f90a42433c24383d501da42da006c0090002059c7e390c10b52168c30390a518be1f1c3f3841907e642dc006804524fe48ec247864d0146190407f8da6808b002400080bf1f8e158c2d181852582069c2758e91008a07146c1400d8012000486086071f8e317c3e387e708320fcc85b87cf0eb6158c01b925f204e13ac0268c6503d9000600080bf001a382c8d88735073e37148f38338801b000405f800d24fe489c0ec8001001a068493f8185017e168c0d381670012181c7cd81391f6e028c2db855b109a1f2441a85250bb1003600683a10a42059c0208001011606840dc80090aea3f044288258801b00040b3808b03aa068469c85a90b4600243a8800d091e356c91d842f04b212947e0400d800206840048fbd0c0e05a40068e668343000405f81a124fe489c0e981d98742148469482590de5074e0d08001017e49fc96080450b46069c0c2811f027217d40e2c1ff0616043a0dac009171d068600081670146022c0ea862b0e6a211419c417b8832345c1db400d82ce022c0ea8845038200140dc85a3017e02f405d8185001a074c2ba845312ca0fdc19a4001838a059c0008397034206d40048f9b0b6e0f540bd41c580020e5c0d08549036b497c004860709d63eec7de8f8303be3ee20d0c24300020e5c0b380090c0e06842a490150ae6077c1ea9054834300041d285750306059c92f8c9f29920fdc4228e1882e7408485581df216500060f0816702e607640e2860700c600247cd811f1f0633642db855b005a183442680470f8a1f1c3e4919f0fce20d420e85d90e4a06840f8800107361bcc28483d91f8500063a2811f06ba06d40008009075615cc245857b07f60fe48d0877b021619ec3519247104a020c3ff8743084e11c20f8c0091f06047c02385f51f3616dc2ad884d0f9220d42ec87c70fce10748cf87c50fa200b41ae81b51f7605a4042941307361d0c26386f301963f0ca0491ea83c3076408f81d9038a156c0f081ed82ce00243038139074e1bcc1ec857108aa142434541e182e607640e28fa300123e6c09c839f02f505ce0ec811f03b205cc12181d9001207841cf8e8083c300240b381d9048640540e2860718be3a043e387e7083a00241d3857320b2077c284905507b215c20b4cfb71f7205a47dd41df9b5e0fcc2ff41d982ce497ca648845193e34dc2ba83f71c31074e26c884502ce02fc0048039017a02ec1cf83a700e215d43a88851004a04f40c983ed06120b7c849908d211603b61f980ec838b15240048fbd02ce497ca018c9f0b6607140048e8b03a607a402385f52139074e004901e838b022c0dd8097001200e405e80bb073e01c47de909d203e42a401281b118be15741ae857b0636001c3e2877b20fe18ec85d417b80123e0c2b9817b1f75069e0d59268832f16ec0bdc08507e61fd46d741738486002480a811f008e07a42fa411f8012047a0b4c3f30c19059e0618ce10376372c0ab80bf02ce01c403b81690e021cf439a8155030a02b404d833882d346c431581850e2217cc65d82d882cf030c670816124be13ac0f0416593720bc44e3414b93920bdc580411f823e429209cc009173103f666980fc817f01ec96a80bf24fe16bc0518442823f00245af411b8b760aca087c0090fa503f60048d3f2742318a07cc00916a102fe96c92d5273a497c0e6807b017e479c18240bf80f602fa062c68505a901a626f92d680870c6c14a854312c900fe34282d88033173c1e14017819a085a004c0430012006400b8565026e492436f850d068603f200bc043003200241c8803f002e01a400183a71d5645e406280ad04de1a4c2c181392461031600c801700122a84a4685f080d3005c0614019802e00240218019069202b48e4925f0bf201a42b281c523f6030c062840b034e069419a4069803217e4056801723f618ac0628735034a0ce200cc017008600640048069034a055c04880c300060e9c290865b01f2043c18380799a520962034c009002e010c00c80c31b960e9c29080790cb603e40d5811b00d2044c13981d28237159436a83150bb608fc343895d0d0901a60218019002e002406183a70a42159403c865b01f217c405480770b46000c2ee811b04e6009c03483368237339427f8875093e236a07cc9b30b7a51ba03cc0170086030c03181571b9615940048591037603e404885c3047e065c0d5868506ee26cca379471096e05cc03c4019807e005c00480430186055c422862b030a1c0400c82d7096e0ada07ec0fd026d01a61e192e50849013e2f486df01f9012e22b924c802f002400b8069009600fc69080ad069200fc183826f25320b34027409f8aca08ca034c04300d200241c88c9f154206ac01f852d002e0c1c1ac8343047a0284051809d088e02d4058833725fa027c07ec5892499027e021839120de027c07e83cf07ca0e5c1d08d2905361bca07ec5230d62115c8ef409f807e025c373809f07be139434086870a02503c21b84a501f902d603892e68163) (ReplayFast.packedGroup 6 0x2e00583a7001200f400583a307ce0206909940f00a70ab477b82ab1e7100f6029803d23f617c405483230b3d00f600583a307d2014c2f880a923f6002c1d1839d007a0204283885b0dc6503c9cc8561046600c41b987c50f8e1f443f3823f082e023c1f98f29055e3ee201ec5f1015247ec01e408180160e8c040830700a617c48fd800b073a0e8c04a83e70dc60f9c0548561046600c41b987c50fa24e643748e7d047d02561d183e70dc617c403b8013084a02a48fd839d094a32849cc80e70449023e7dd82af1e55014e00480531b9e002a029c00b0746014a040d40f07cd01fe2a182d280a70004185804d21123ed476a908d0062020462f87cf0eba02643cb814901a20cbc84d831b09f10136047816505de0bdc568403da73201fa005c00b178a4f6439b8793067100de7e0802f8c3e4202005c009006e0e641d2803d1472014c12290bd1f823b6485590b3041240840d8802f01020d7c1f9804d1b5e025446387db05d2032c0054053806e0e6451c83a500020de402990bd215642cc1f9809523f64b2c9f8853d0cd6434407e852b0cbe2b6a07ed0cd1f82080410782c7054a420204ad0b3217a42ac1f990cd1f820c2c849820102d1014e03c829a806f00041f483e701fa0f9c1f4800100a600dc04a83a8806f130c7e090a11db243348598209204200dc0d38c5f01022d442bc87cf0f8e03443ae87490dd2434404c82ab243e0abc32e8537127a272204ac09523f6015403b8259045706ac14481418282084e0de847e812b0c2c14040538752014c0dc91831c16163403b91fb23363234185821304320c4c0128095045647e2122c3a500f20a2211ecd7d026d087e79682af218503f609b924d0da61b7407e84568387070c27141c58e6209da018c0370565003684c8ed52112423c84b823d211600c4902855b0c1e15dc3e381c5001a1d2428383f10b320914515904f0b9a356c04983ef043e1394261825705da34d4a2642fb8fb20eec1dc42ed935e10044fe42eb832a15fc09442e9884a17c2138d1bb04e10b9e2758ce082ef14f40bb42d7950229f424a89aa85a714d42f442bf82262d4215dca4115fe2bdc1738abe856f10ec20742b380623ab214dc15727e240e4056869304b109b69f9805327e202b41364079873201e2147cf35078a3f12112c1c304490a261838281821a044a11ccfb51e4a0c6c11c422f837608ba13fc0090ae109f6004857284ef0bf428a427585060bea130c00916cd049e17b812680b7098402d4273815211ca127c009049d094e004825283db192c0f6426f8e6e1382135c0092411099e2858d28819f125c06742638d0e16aa124cf251f6a0abc84d4225844a3bda11fd0b9216231bc83042259e320904750411b811e089203fcfb51daa4224845908f209e423403f811a847b3b548479089211642641b2908c832f3ee47dd8f831f7a065c7cd423b9f6a3c9411cc2a320f908de12c90928467429c7db82af1e4d03a632180e8845b0b54a6583ec818b03140dc82d0812b00942128094845311342c79122844b2b9c56382fd1379084e1ce8374841f3b843049092840b0bdc5d141ff85e20bbc50a41fb85ca2da20fcc0e3032501d6922807524ba13d20fbc505032900160e0800500a611d20e1c0eb0385079e00d8fb51cd607bc7c340e98c8203a200dc01b03ce07ec0fc8e7883db0c7c14a41eb89624cea0f0ce0b075905061a381408207040c19c41df817e0b5a0c7c19f091904fe09f84ba81f34f2451d407da04642fc82d90b5032e42b2037ca0f1422131c50b405d99e247b48ff805c800301bc000807d0bca063c98591e70186532407c418f8002179470c818e83af134c2688a44831f01f4061413b831e4f1207cc0a308f502fe22388c8811f0bcc17682f513fd01f603e806f017e023c09d930b0bf20772048d089211a425483e909106ce3ed2047c00100fa027405180bb017a00e4037863f06d2179405f925f273a023c985873d1db601c4228830729a60cda047c001011e01f60ab806f0c7e00042f280bf0012181c03e83d307ba4f9c1cc83a3090e096407c809103c23964985833880fb055c037863f27da02fc03b81df00fa17e40ee815505b217c40de8425051e101203ec1df00ee055c037863f06d202fc9858155061606e400085dd0bca0b5403e81d719760ce419882b51bed077e03780bf0012181c25b81df0bf207741838ed5212e422408686b92035077e05f815700021794037930b03d60db203ec0010bca02fc34192ca80df01f4051800103da01f40ef81f7017e479c311806f1db507de05180bf0002188c310803903563b6c05a830700de09ac08841f1868a064a0f6c07d0277028c0f8409182e642f203ec0010c42188c05f80c302ae372c0ef81ed23f63b6c0d58185012201f419381f70e1216fca2184cd0882036c09d41f7817e000431186210186372c22b8195074e0c1c29080f90d0e1a044ae852680fb01f400080c303da47ec0c286231db6077c0ab80bf066e0c34183407d8002055c0f691fb035602443118edb03be372c6988621017e065419b807d060d07b60ef8157018602fc0f6927f030a07dc384815506d907de00080bf0c4618840618dcb032a0e9c1b6852101f21a1c12c41f183be0ce20f6c15703d70ce40f0c001034a106c04841df8bca000600080d883b3131454841d38012)) (q (ReplayFast.packedGroup 6 0x26844e3804d137e03fc78283290dce0a744db8f4301e70efc08289c081af013419689a101ae03dc4de40d781ae043480440d785562982029c14b0bae19740298caf200e0aa414e80d71ee9014e8ad807f00a6402414e90ed070a443c18d8eef048241d203bc0e501c6013408982f701e60cb40888a4315ce03fc03b411185ee01341968a4301de043417b8a4301de2982086c2ab01fe3c12079c0e305ee052c2eb842d15cd039608980d481c72be417b89c2801b00344e382e31369003617b800c81af43ac6a1910f01ad036e21d81f480af015c960402380462f0206bc31b12e103560049092819300249b540bd85423eca04dc0ad2919023e5a683551456304a040c0b909a20762037c06f092a0202043c421032101661c4805881032f9c2638bde80e3020484b40398012070a003c1d3204d000e00180bd000e00040bb933b0012000c01c800700020dfc04e8087017601c4012809301ae070a027c3910aca013a043c34306920d1c550830900d101de3738b3a80eb04f435a403d82ba056c0c940078012001c01e83a300ea1e4c001839907aa0f841228086807b00240dc80750686000c05e807100ee47843ee8701011e4fc4918803d0a6214f43338098811f000c05d80bd007202740128093045901de03a8343000602ec05e8071000e0e8c1cc803900ee0c1a03ac0090006001c1d18399061601d4000810d011e0b7c84b908f2116424c80d809b07c2426204dc60f18964eec414846b22d1023e69483d507c20f7c0d48259010f42f486690cf0c1e05ca03ac1b9061601a400180bb017a01c401c807505be4fc4136803d0116023c0124075861601a400180bb017a01c400383a3073200e4694809d04a21acc03a407783720b2c0438193004a039403acd2907aa0f7c1f081a904b242f486690cf215642cc86290cb0c1e16d41f984a902f5004e38880c8800f001c038801300120c1c76d87030dfe000c3ee8343017602f403b81b7066e01d404c84e9085248c42bf80d5193e07f2047c0930475004e0048007060e01340018fb5211e422484b8d5d017602f4038809d014606dc19c80132036069c30780990dca4262009c0031f6a422462f87c70fce357405d80bd036e423c84b808f0026020420c4079879a129203ac539037a152c33381c2800f001c001803900e201d476d87dd0e02532c0884075800602ec1a3803900c601e40dc8381021a01d41974079868e000c05d80bd0072026c197809d088e185401240138dca0262003c009068e000c05e80bb000e057c0db400785b6018c00381b90a7206f42a5847f0026070c46d887502fa233432886670cee4bf43b788d0800f0c2c0388003007202ec1a380bd012e036c00e80070126044403c92fd04b2129428b40db80e2035606a8002807b02ec05e8349082a00f206ac0390a99024e06f81f8811f0fc484780bb017a00e40dc918304da009484583ff07e6123c84640818c1e426203cd1ab073a328203bc0a3000501d60008e4b0136236c46a8875119a07144614069868e0b7c6ae405580ea13d4232822880a715f47bb40519e4e1124797403d84da447201dc2970c86038c06f81f10529003617982e11569002e792909b054e41f2001c009001a000c0058ed723f613ac2a2400d801200ec0018fbd1dae00340018fbd1dae090482b800105560344861403b80060c2c847400d849a4302001c009001a000c005804d23f600f2006c00300aa002c1e985588007000c1d38009001a01a401d805101020fba028c003001a00ec2f880a900aa3b6c37f800b0fba34c41ad83d71d260dac252866908621c6c029403b801a015400591fb09d61e5a006c009009a00340018055073a0fc49d1874d03ba03ca006c04d001900c64f989fd082627ea006c00309160154005800100c64224092803106e61f143f7879700760e74006403b9ab6129c04981bb211201441eb803b212a01c401282c301b6424406a907c80a308e491240038012000c03480030f260d0c02a80011a62055c76d81ab0be21c0437f8051015201dc1bf839f02ee121c03c82c3011d01de00180551a620d0c0d58051001647ec275879300ee0ea4705810d16a208ac67240e782ee4cea001c1410002039c00193a31541039e0a080af02ae4a8c43d805501cd050600480550016013484990890ab23ed42b18c5f0f9620443cb8d5b07ae129c84a850908aa062c26d86c121f503f6026856e81e742247da908b203609c462f40e7809a08da04cc05304910256a7784b080ab0024183830b0686000402a837f074e0e7c1d281770f2634a4698815700e201dc8fd81ab0be20ba40c28c59015201e416180db05b21c24047d40f06d501e612c933b17590156185805500d302bc2f8405580aa0e741d1830706160d0c005807910b61cfc0d79459281e055c03b85f101520f5c26f80690a7e17142a18547032a10dc164850280f301541ce83070616002c03b84a50be202a48fd81570d0e122403c82e90372084a03cc43101ce0f3c079847e80ab0c1c185800b0f26015404a808f00f2002a04ac793001647ec0d585f101520254047c113011e0ea204ac07700e2055c00583991c160504646854127b600941459429057d01e620185f080ab0c2c3c98307001601541d48079011f0f4c8bc40558f260c1c02a807723f606ac705814104b2082201ec3d305cd) (q (ReplayFast.packedGroup 6 0x884307804504fa04860bd85e30205017e0c181e3001207b4024804704fa0e6c0b586f302423e0c10880cd0432017a090c1e30012158c5c58121021e08446ee41ed8bea360c2b18fc683cf4c841d6418380f6060a0eec0011389008e5128022838f284c500865502b228420a0c413234d037e00082930562050406f8c58838b013c93440d7833e035a0e1c07b058906be03d827281a300040684135861e04d208ac1e3022901a62a88068811f4744047406f8a0e01ba0bdc17b044106461e081f482e315940b8417780f64802068c00900ea03440bb84a101fe0c6c0e1418b87c601d20bec477041105de20d939d00e9050e391814282570a74095409f8e321c0c3888621013d05c62b683b082db006411041438bde175c0a1413d8bda104c1da4031800200c2095c009210d0436051803881fb03f40ff820480f305dc0c5812a80e7078c039407780ee01e2083c19123c503e60d5804f815a013a06bc28305f20d52064c19f092e19dc17e8c5480fb000c006407989460e1c1c581af081d01de1c387030e22128c0e34075a5aa00e2036c0030e1e030a027c003018d010e021872f1c59010e57b872915f100e600180c2806f0d0c3348018806b18040b84033821a03e2010c2cd03d9006696a80a301fe006401083010d8600041ac832923ce050401c402180320c040d581c504220004019856509ee16943a58e6325aa1b0c13980b50b82048c05080a307c60f841128025066e216c01091c700aa00240368035175a041c95a80751b22435c06b865d17e500d6000848b073601f40ee81f102fa02046b682bd17dd00ce96a801906b20c040d581c50422078c04e80a101460cdc2d386c3016a474c01b83d907be00cc3c983ab23ba13cc01a81fd106500ce1cd803309e6083c01a8424806700cc8f38001028e128c027813d00122d140f340378146028442d80770012041c0e180370086471c13f93df00e901de8f383a1073600cc1f284eb0012101c0f34019838a08442c882db000200642e892d50246028c1f183db07c20ce497e928d00f200245db8bad0d1e096495a8107058a03ec6c8807680f34bf41cd807880334b540e28211000202740508e1925fa1fe400c848b01920eac12c838700120e3c5db810712da0eca064c48b07be0e5c06482588033028400c8009006d00660e28e190ff2006497e80a301420274108839b02da139403c416d8ff2279c091886b07ca15fc3a684eb04021bfc182832f020605b423340198b4e16b4051821107aa0f7c921886b060a07e419782d90dfe0a340de831b003108ce0d692d28457022c99e41c5843607141638038838b086c1828039058e06ac8f381c48453128c1c941c586b20712112c3511cc614a2109ca530949083e27984a5086220ca105c35f00921d1a104c43f07250806291853f0dd507f6218802483f30c141978339061a1baa0ebc31b03ad04f60548235027a14ec2a1868905d506460c88e7a83ef11fc9ed839283e70f348d74017802e08820f7c1ef173d00ce01991fc80bf06e402f802483e307c40f984d109aa29620f9cb6508262dfa0f8cb7b16d2135c52d41ef9722104c5d0413b827612220f6c5870329079e08f8139230a09f2032c02d27ca01920f2c32f0fba0cda0f0c7670ffe4afc60e8e4283bb3ef42888e69043d00de7e090d1006e0abc7348f3081ef03dc3c98bc50671062e2308449219104360c5810d15f504ae863844f21ad01d60408509025500860108074816f02dc99c405b8312016a09ec5c7027905e600088d481630fb40584135867a04d20a1c00902f1020626e808102850766185800c83a32c544e88b2a827b0994a46413b8e0204f208ac1e1041501ce001813a80c301cc0e8811500c1075e049829283a72c2424041c583da0ac418141b7887646520d7c181233901ee03d8002834f1cdc945419183de07947364079860a01e40b2418b83ae03e20c2cb0115f21354521417d8d361a6426984d7182d05ee180824a82ef427c853844b214505ce72e844d1cdd05c604a866a82d30b3418241658a3a12920aecfc321a6080c746415b8bde17b45514155870e129207cc0f915c5052e2cb827882872a5c2658a8c809f10dca77804e82830a54a7784ec827b1c24388871503ed049623684c082230bc416e8b6c821b135c51f4105a91a05c207eca1505e21952079c31d05a10396004823a81b3039406c89fa81cb0bdc1778bb481b30bc4514406986e6050c2aa404f899210da006c04f01b20394006835b076203cc0268796809f0364004800d06b601a4027873b14e2195c79e40e5801a53e4072823c81b30364006835b01f90366006835b01b2013408740d9801200341ad81bb011604141d883af008204ec06c82df07da4f6490087011c16055206cc0d92126425c84c908f0c1e2bf41b889c4820b003400081ad018e48041c8948c81e703cc07bc7370dd21462079c56d0e960f7479e40e587c63cf2071c0a10a99006e0f981e700364902032c02d00c9035e5fa849d182d0326921848680ef17b45e04053833e2d32006c001001a01dc02982f305ea28b203bc053009a1f74006805305e60bd451885d7037e002409d81371f8d014e064800d81ca50cc07280e3001a01340898077138e014c19689a101ae04144df80f705520a7c7e983290dce03cc4db4105a35e0864321829881ef) (ReplayFast.packedGroup 6 0x6a02bc01b014e03fc196802b8cd201ec05d401b80da034c552801b005e01cc18382c7166a0004599859700120a3a00dc00301a62a940008b33014e06ac0138391018e048c05a87f9018602bc0548057164a006c083830708262cc405180a1256600ac058833681a7029c0d5807b23c9029e58b80ad1bee002407e80ff181a0ce419792fd0caa299c0008ba117461ca43478b9f298e2e740a28d3b03de3cb2041c00907a101de041807715aa52c4592408395be52c4596405380f606b4029823314e5014e02991e51495014e0008a830bda13f44d58a67033e2a1439682fd067622ac45480a704f6014c3dd87bf0f6e1d9c3ff87a310961e2c12f825d01e6296406f84970cee03240858e9b279e311495f88230aa618c46bd80d3005216e4041874e81e7088c05384fd021219e43aa8d7b10460a1409a812d0d420c9453140ef89464f6206fca7d0382392c16d8a8514ce014c3df87bd103a20ec0a08a8101be078c010814a81bf29f40e08e4b14764bf403d80dd8cd20062066c10119b6167a065c18301bd02ee0c1816c8033060c00c4035830600d205cc18303ad005e0c180168097060c02540ab830607aa02bc18300ad024e0c18092807b060c01e409583060252052c183048d026e0c184b0810b060c62c408183060652035c1830325019e5f58bf9174205d45414065810235b405c8e2917dd017e03d815080b71cb424f805981de52d4701816f00c6475c0a74047a74e4a1c093401180220a2c116404580b206da017c1e300062ea2016c07b1a3900ae0c18104804300045418a851476165c4d582ff0e52299c0cf828301ae1eec4258e9b14fa0084540802b0d3a1be465284a300022a0c6be85d7150d00ae4d58a3b05fe000454185970e52035c3dd884b1d3629f4141819f09164f646be838b150e29cc2f685d71949008654289ab14760bfc0008a830b2e1ca453380d70f76212c74d8a7d093e104c0b18a73061629641c380af163e07ca009c18701e5001e0c180010026001c04d80bb072200ac00080070136004c1c882110302063402d802105aa1c048f091af005a150c00480a326760ce497e84a504b200ba010c0ad000e026c054805b046202ac010402d800202b40578007013602a4009839109d608c41118009015606340c080a51f7a3eec01681c100b6084418d80091f6a025c16a91af0e0205ac12791e11f721e141f9878b04b60742016c1830176000404d83910057150c10b933b00310086050822e8027001c00480bb012e004c7de8fc71f8a183c05480ad015601141118009015e0004010824f04361e145558ab715b1004e004802b036202a405680bb0156001c022809b0b6613ac1188223066602bc0008013185a3a447478e8b1d12183c1b0831b00423a1410d8e7715562b642bc8db31b6a0fd4414882f105a1e443bd87ed106a18e431a841d0bb21c9437e402b8aba155c86c4013800e002405d802d00be004c0238021204d004e0048007005a017c860802b015202b405d80ab008a019c009875280bf02b40548231001202ec02f831b20fe0a8c3878f2c80bf00ac30781a102ce02a405680ab008a08c41118009015e063405280010636008410d901d03ee27145558ab304b61e343d193bf15f900860c1809b0a7602b40548129015e060400081c500b60884010816c805b02a405680070462002418d802c8043008436d84e8808b078c6638ba8805b1c3c147401383061d1401580070136150c299853b0b6602b42758009015602ec05781810406019c3ab875b106a1f3c4188013005a42dc59490af07260e5486780450266409c0e2805b02da325c8d540458d1a4cdc86e402d840600ac04d85430a6616cc05680ab017602a430781a108de17640c180090d821974333816d198e40a2009cc5f214a183c2ec846f0d82197433390a6800f002405d80ad0a9204e4009802d04c2001c705827d00920114015820302ce019c3078753285e1d1459490b718be0f5408f40458176004c05680071c1609f42a4802d04c200247e38f9b0c1e01146d48fba800f02ec09c8549005a0984009800900022ea400381b30af2011c02f8fc71f3617d43078551188e16dc08f88d702f2068441480410ef610940148ef7221e03747d9863b1f7d017e02385790056155c03387530eb61df441881c90b3a0ae41718307021d00b60c18013017604e42a48009015a06040c48057000e011c016839704fa0f540cb802b03d2019c3a987451b5e415412190b6805b060c05d8139002602b40c0818900ae001c02381b30012000408f835d005a0284086805f00ca03b43798fc71f360e6c902837f04fa1f14212857b0efa032c3a1822718e6072a032c183015a06040c480570012019407f8084800f0024003406580d6047422e800900ca06fc0238f82810b3bdc0768f0e80bf0024006801b07362df40f6401383c602ec09c8549001202b40c480a10146004c130821b03721094065805f04fa01240f6811f07aa03340d8802b0aae082c6f8860f20be021485b405f8442048410d40138306028c05080bb027202ac05780ad015206340c0818900be047c1ea83df0ad2004c10b80190742325c379851b04b24e7c24140cd8a92002405681891f8e3e6c7dd81f10ad2004c9cf81968027060c05680a9030206240dc8211019a1094009822d051607920f8c2610436)))) (q (q (ReplayFast.packedGroup 6 0x1de25180f6805337fca134027804e00a2029c50f00a602f47e4406f87ce0fa437484f280db0024007c06d1f7a087c0368511221e03340078e6880db01b402d8f2c80db03ac7de8f2d054641fc3218021242e13a42cf8c61036901ae61a923900f101a605a822880cf03fc028405fa97e01f201dc03b0046058409180e9267500ee0bf818d00be0b3c317803b0046024c8df80b90f2d017e31780e500b7007c07f405995ba2ae40a18aa280af078c7058c2880a70aac095405180123c9201fc2f7173500e60689298806f006410b402b88ee1612010c07b0c864cec9ca83b10db61b9c015928b004200a434384a480431b6c373928b003e4e5407f800100f64e4c2998567075a084c2528b0904aa002c004802080573274194831b0dca27ac182810e80531b6c3688080804f08840b4821a804b46ac01a402380120262010c17300a2397200dc56701360f0a00ace0b005d002e005801b002a2a94010800115ca26f4571819f00124a743df881d0e62008c56a814115cd008e0568df714762b8c70392af19ca222c5704021801600540bb8aa4802b006c005834b005600dc00a80210d062cc2010c01b0042052400a834b0671008600a801b0056009401380ad0042008a013cb37164a175c09e4025802a00ac03d800b003602bc0128dbb1495009601c803700521cc47038025004d00e639880d704d6285a013c7bf103a144c0568df7255e0192012c01f05ad008e0568023004a00240138e0725262ce40c8806e804f04f400f8a72804b02b42f5860300420ed4011c5d71bee2a1a010c4131bee29ca00fc07b2749005603d93a500360d2c005807b002a122c0ec40158036002c000800900f600ac01b834b023600a404787bb10961ef441d801f004a165c01187bf103a1e0c39880b30582005470b865100421be433986750c3617442ea85d310d6076c0e3802712d205044a54027804e14bc3bf81bf1c0648841064027836206cc10640258696009200fc02300360d2c005811b004e00ac01b807b00122cd400f8025894a076200fcbf300f6381c5e181590826164400f8a250916343c1d883af0d620dec1c783c90049008e00580390986006c1a5800b02360004004802b006e00a404787bb1096025c02b8597007e0604011805307b24a9a011c59709860d2c08d80290e6200040e3802300421394648813117d2127c1c140578e6228540708a84807f025c261801b0696002c03d803f03b1014e5888383002a19dc5f0403f8056165c00d834b0016046c0008009006e00a404787bb10961cc424584a50706385c5988a8116d202b46488119007d00de398807b00120d2c061811b012e00dc6be84ef034e09bc251805309864a7c64887bb0262212c5f68a0f0e0e2f7a024c007018d00de03d834b0186025c08d80090146014c0cd81d90916128c01b8a0d02a6285201bc4a309164a7c3dc87870f76212c3b3819b006e2f945fd92bf0bae05d41298bed04062a2c65285ed178500de39885971d3600da01fc12d00d500de24584a306a62f9c37c85d704e900ae03d8001003600241a58a131666067c17c80ad005606b41a680c117ee1eec04b872d0ffe212c97e8df700ce137c94581a90dfe122c2518be31d364f3c2c8841f03c20f5425c402b803600045998001256a000450982f917e21ccc0568df700b22a0a012c0250862166a014c1a3033e2842005c01b0056002c0048029006e0734a254037805201ec10d8567015a15fc2fe94b106964b547808037065619a201bd39301fe0c140b28267006b096428b402980f600a400082210ace19a499d91c30db6029404d8151021d00a616d8111039a00da005c075004e006c015807b0012106c07f94b10032106c01f81cd0092073c04b834b0f3a02b4000800b00ae00d41a6909b1e4a3a1c050809d0f7200a40128787065e078c18d829123320ce420886c1055e16b41bc8253212e4224307806880af49f418d93668017006401f81cd0222002a024c111211d00d61a580350d3e104c50082e516c100fe00c8037815a15fc02f8268806b07ec508402b8056006c0008b330e62274c0cf81e3166a0bf403d80350b2a164c00483550f7e207401b8b310932033c0a08b2d164a02bc3128387163e292c3ef8b2e806f006c0008b330e62274c0cf82fd06aa1eec47688f1035a4bf459b85d7007e4a2c28d87030916128c59684fb03c200dc1ca85ed0e9a2c9201fc4c309be34445974037833e0bf41aa87bb0ffe1d9c3db833b092e19dc064810b257e390c4118653188a01243529404806b274c00d8b3505fa00045998731033e078c00483550f76212c74d8037166201dc97e85ed006a2cda01bcb3513a6006c0008b330e620bf40cf800906aa1eec4258e9b165a1efc40e807b093205040b18ad7164a2c1432880af254e0e1c00c83c103e500d60008b33003600242eb80fa805700ac01a92fd1662006c4e982ef00022ccc59a805b093e292c00494a3019e424c582832b165a0e6c21c4035803601ec1a580270422006499b856727260c143fc803e805701ec06e89d300362cdc177866928c6015a00dc655014e034c59a82f7003600ac03d80350cd22cdc01b865d00af002484d403580f600043ee8739003202ac36180348057006c06980a70356195402b802b0fba1ce419683290602292c58780cb160a0024143402b8056) (ReplayFast.packedGroup 5 0x62c01c807b005615b40078015000232bc03f85d100171f5c005402b80f6003c0068001002a169403f8e630bd21704016802f007201ec1d680330056515a019c03900f60f8c26f8cf104260492017c03900f600b400080150bd217040078caf00fe1744a50800a804701ec03b81ad00b9002e004807b00020f9c04b80a300d6002c12a811500ae010a00ac023001f00cc0d5801f002a01eca068019001200e400092fd23ce01d41f183e1075a382c2038123001e1fe4017804a806701eca0680190615005603d940d0032043403d8009007200540c5815d007201eca06807507c20ec41d683db012e00640c5805b006600540048055009e095470590a31f863a34076902280ab00042d2807f1cc6174406d817d0086015402bcae514762ba44de8ae10e520664222404f8002016c03f940d007201ec2b68171075a315c027403380f65284000803900f650342d28033075a005400c800900b6019419c81ab23ce015c3fc8123186a003c025c0850a5500ce000856d07c20f4c1ee8032802b00042d2803900f6130c0258015075a15b41f083d3006733c41124015809601eca06801900720194019833923ce0052032c0011cc603dc0d68a8b00d1012e00084c31cc601ec01c806501ee06b494580750e060f6c1f081f500d20eb201cd40d007201ec0008019026e00e4000807b00321b7c36a804a807300e4011c6e500b6008a01cc001026e00e498183368073027c000807b0aca2aec09b80390b4a034409180c30146028419c81ab011a0ad400b407d822e055c0d7864e808b011415b401d800207745678a4113de2bfa008c01d0021019e38881d2809f0154005404380862be4027806700862be4027873f01de2bbc573800115fa496c0a38a43010e2bd2033d2b31601013e004804f14862b9c4e380f1009a0c2c033404f80862be457389c715a2013418580f5031e0144577940f0299010e00f8043009e0004040404f811e010c580801f14861c942838185033a01f42eb841303562b6c0d7804f00f602bc8ff822b155a025c0508143088a2b0457a81910782022405b84508087007c521804309a62b9a021c0930a0e00040218afd003e290c0ce809b104213c4041851281371f0450d832915a1024e28380010086007c521819d158204bc57384d3138e044c0788b3c811f000457e408181022bf4568807b011e09ec9008aac811f2c045688a431a8e1efc3b889c700f62c045218ae709ae475ca33408195fa2b4457c818501022ab413d8feb2526020e2458ce50826070c56d408195fa2b4457c818500123fac9498ce50826381c56d407d833a13542eb80830dea081a03cc0490185)) (q (ReplayFast.packedGroup 4 0x24036804d00e100de03a807b001606b4024403580f6077a019c02d043500be30184588047008c00c40178246479400b402d80f600dc011821680570bc450440258132443c02940238cd2008c00e86db01ce159c9c9801f0cd64cdc0558641001203fc6be821500560094182402ba3ce002403380348047159c9c9801f001600742d78307061600243c9866906524eac13180ff0069007633492fd0736159c3359337094a152c3208d49027605fc03e40158356002c007c07b00f1000e0078acf0356000c0058078801f2b940ee834b001e2bdc02182fb002a13bc57f830b01ea011c028806302be030a00ac00f15ee010c1a592fd0039003e0ee82ef001e134c0868a40801f077424d8ef0801700e403d800b001e0882005c0150002398c007803900f61744015870b157615b41d6800b07ae0f8c1b18023005a139c35e802f01f20cd2017c4c3001a122c0048115057601640ad802f082612b2017cafb1552050c55e402d803e01ba005c001002a00ac55d856d00f6003c657807f00721744005803900f6000400a802b157615b41d6800f001a1bfc94584a5071e084c2d287d707ce028409f402b80f6003c0068001002a169403f8e63007200ac2b683ad031600b401783db0142515c1c78690805f00e403d83ad19e2008c10984bc805b) (q (ReplayFast.packedGroup 3 0xbbc01f4009800e27ac001807b0c4a0cbc00685ad001206ec0dc81bd0026040a004c00900161a0401a400d80f61894197800713d6000c01b8b3f043a017c005837902aa0eb2005c07b017e000c030802f0012150c8b780c4801302bc022400780f6000c11082170b06001c2b480c3008253c409187f9006e0e5c1d080d504b2121c69484830cfe005c0d283d507be14a421e918d0075001e0058075001a001c004800300f61fe40168079021e53c401e85830356022c0ea8025067247d437386db0036502c2e68090801b01ec1108003800601d403d800d003a002401240038016000c0d5800e8007002c00080730006) (ReplayFast.packedGroup 2 0xf807b0006001400c807500020ce4010809d0046048c019810303aa009a000c00300f60064011800123ce1b0c1ac817b012a079a002c003002a0c2a001c00300f6001c0d587dd1db6030ca78801f044200b400b80050e02038c0088336800f001c01b806d0002036401484130012002c01580308017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33726 : (runProg 6 (evenMask 217) (s33726,get4 s33726 0) p33726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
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
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h72 h76 h82 h86 h88 h90 h94 h100 h102 h104 h106 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7280 u82 82),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5029 u76 76) u106 106),Z985,Z985⟩,⟨Z2002,(R Z5855 u124 124),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6615,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4080 u76 76),(R Z7496 u88 88),(R u1 Z201 1)⟩,⟨(R u22 Z1197 22),(R Z5174 u106 106),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2236,Z6084,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R Z6779 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4358,Z7665,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1425,(R Z5312 u124 124),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6215 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4692,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),Z5660,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6399 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R Z7173 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7315 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5047 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2084,Z5955,Z2084,Z2084⟩,⟨Z2886,Z6656,Z2886,Z2886⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4140,(R Z7526 u88 88),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u26 Z1292 26),Z5211,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2263 u36 36),Z6110,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3124,(R Z6887 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z585,Z4460,Z7757,Z585⟩,⟨(R u94 Z1481 94),(R Z5462 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2505 u104 104),Z6244,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3265 63),Z7081,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4904 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1858 100),(R Z5735 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2673 u36 36),Z6448,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3574,(R Z7192 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z7385,(R u65 Z68 65)⟩,⟨(R u22 Z1082 22),Z5070,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2137,Z6016,Z2137,Z2137⟩,⟨(R u113 Z2946 113),Z6691,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4204,(R (R Z7550 u88 88) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1363,(R Z5256 u124 124),Z1363,Z1363⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨Z3177,(R Z6916 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4542,Z7817,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5499,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6298,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u124 124),(R Z7100 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z917,(R Z4932 u76 76),Z917,Z917⟩,⟨(R u102 Z1899 102),(R Z5819 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,(R (R Z7210 u82 82) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3877,(R Z7410 u88 88),Z139⟩,⟨Z1167,Z5126,Z1167,Z1167⟩,⟨Z2153,Z6044,Z2153,Z2153⟩,⟨(R u26 Z2984 26),Z6747,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,Z7576,(R u65 Z447 65)⟩,⟨(R u26 Z1397 26),(R Z5293 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2377,(R Z6184 u82 82),Z2377,Z2377⟩,⟨(R u94 Z3219 94),Z6977,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z715,(R Z4654 u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5625 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6363 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩,⟨⟨Z969,(R Z4980 u76 76),Z969,Z969⟩,⟨(R u102 Z1969 102),(R Z5839 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2790,Z6583,Z2790,Z2790⟩,⟨Z3665,(R Z7233 u82 82),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R Z7286 u82 82),(R u1 Z9 1)⟩,⟨Z989,(R (R Z5034 u76 76) u124 124),Z989,Z989⟩,⟨(R Z2024 u104 104),Z5859,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z6623,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),(R Z4098 u76 76),(R Z7502 u88 88),(R u65 Z225 65)⟩,⟨Z1261,Z5178,Z1261,Z1261⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨(R Z3068 u124 124),(R Z6798 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4366,Z7678,(R u15 Z518 15)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5441 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2465,(R Z6220 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3253 127),(R Z7050 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1797 100),(R Z5690 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),Z6411,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3530,(R Z7178 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7319 u88 88),(R u1 Z37 1)⟩,⟨(R u22 Z1027 22),(R (R Z5052 u76 76) u124 124),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),Z6664,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4161 u106 106),(R (R Z7532 u88 88) u104 104),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u26 Z1302 26),Z5218,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6901 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z590,(R Z4488 u106 106),Z7764,Z590⟩,⟨(R u94 Z1530 94),Z5485,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2516 49),Z6264,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3269 63),(R Z7086 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4913 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5739,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2685 100),Z6472,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3589,(R Z7197 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,Z7395,(R u1 Z92 1)⟩,⟨(R u22 Z1089 22),Z5091,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2141,Z6023,Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4226 u106 106),(R Z7556 u88 88),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1371,Z5262,Z1371,Z1371⟩,⟨Z2352,Z6163,Z2352,Z2352⟩,⟨(R Z3199 u30 30),Z6934,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z671,(R Z4622 u106 106),(R Z7826 u104 104),Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6316,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7108,Z3320,Z3320⟩⟩,⟨⟨Z941,(R Z4936 u76 76),Z941,Z941⟩,⟨(R u102 Z1906 102),Z5824,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),Z6556,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,(R (R Z7214 u82 82) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,Z7444,(R Z165 u36 36)⟩,⟨(R Z1176 u88 88),Z5143,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2159,Z6052,Z2159,Z2159⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6751 u82 82),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z455,Z4338,(R Z7617 u104 104),Z455⟩,⟨Z1403,(R Z5297 u106 106),Z1403,Z1403⟩,⟨Z2384,(R Z6196 u82 82),Z2384,Z2384⟩,⟨(R u94 Z3223 94),(R Z7020 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4659 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5634 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,(R Z7156 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z973,(R Z4988 u76 76),Z973,Z973⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5843 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2801 u86 86),Z6591,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3691,(R Z7251 u82 82),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R Z7291 u82 82),(R u65 Z21 65)⟩,⟨Z1005,(R (R Z5038 u76 76) u106 106),Z1005,Z1005⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨Z2872,Z6628,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),(R Z4110 u76 76),(R Z7506 u88 88),(R u65 Z237 65)⟩,⟨Z1280,Z5186,Z1280,Z1280⟩,⟨Z2246,Z6098,Z2246,Z2246⟩,⟨Z3087,(R Z6804 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4438,Z7685,(R u79 Z550 79)⟩,⟨Z1465,Z5450,Z1465,Z1465⟩,⟨Z2476,(R Z6226 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4712,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R Z5725 u106 106),Z1808,Z1808⟩,⟨Z2647,(R Z6424 u104 104),Z2647,Z2647⟩,⟨Z3543,(R Z7183 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7341,(R u1 Z42 1)⟩,⟨(R Z1070 u86 86),(R (R Z5056 u76 76) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2122,Z5994,Z2122,Z2122⟩,⟨(R u49 Z2917 49),Z6672,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4172,(R Z7538 u88 88),(R u79 Z340 79)⟩,⟨(R (R u26 Z1309 26) u30 30),Z5236,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2304,Z6131,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R Z6907 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4508 u124 124),Z7775,(R u15 Z622 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5490 u106 106),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z6280,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R Z7090 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4919 u76 76) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5744,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2695 u124 124),Z6483,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3595,(R Z7201 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R Z7401 u88 88),(R u65 Z116 65)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5099,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2145,Z6031,Z2145,Z2145⟩,⟨Z2965,Z6706,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z4238,(R Z7560 u88 88),(R u1 Z421 1)⟩,⟨Z1388,(R Z5266 u124 124),Z1388,Z1388⟩,⟨Z2360,(R Z6169 u82 82),Z2360,Z2360⟩,⟨(R u94 Z3210 94),Z6944,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z693,Z4632,Z7836,Z693⟩,⟨(R Z1629 u30 30),Z5507,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z7128,Z3327,Z3327⟩⟩,⟨⟨Z951,(R Z4958 u76 76),Z951,Z951⟩,⟨(R u102 Z1955 102),Z5828,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2753,Z6563,Z2753,Z2753⟩,⟨Z3642,(R (R Z7220 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z3886,Z7480,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨Z2212,Z6067,Z2212,Z2212⟩,⟨Z3018,(R Z6761 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4343 u106 106),Z7631,Z472⟩,⟨(R u26 Z1407 26),Z5303,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2394 102),(R Z6202 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z7034,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4666 u106 106) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5640,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),(R Z6380 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩,⟨⟨Z977,(R Z4999 u76 76),Z977,Z977⟩,⟨Z1977,(R Z5847 u106 106),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R Z7256 u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7307 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5042 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),(R Z5872 u124 124),(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨Z2880,(R Z6644 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4122,(R Z7510 u88 88),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1286 u90 90),(R Z5190 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2254,(R Z6103 u82 82),Z2254,Z2254⟩,⟨Z3094,(R Z6867 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z557 79),Z4452,Z7747,(R u79 Z557 79)⟩,⟨(R Z1471 u30 30),Z5458,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2501 u104 104),(R Z6232 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3261 127),(R Z7068 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1848 100),Z5729,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2668 u36 36),Z6438,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3564,(R Z7187 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7361,(R u65 Z62 65)⟩,⟨Z1075,Z5065,Z1075,Z1075⟩,⟨(R Z2131 u106 106),Z5999,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2930 49),Z6680,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4184 u124 124),(R Z7545 u88 88),(R u79 Z346 79)⟩,⟨Z1341,Z5250,Z1341,Z1341⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6912 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4532,Z7804,(R u79 Z647 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5495,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2529 113),Z6288,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R Z7094 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5750 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2718 49),Z6535,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3615,(R (R Z7206 u82 82) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7406 u88 88),(R u65 Z127 65)⟩,⟨Z1141,(R Z5120 u106 106),Z1141,Z1141⟩,⟨Z2149,(R Z6036 u82 82),Z2149,Z2149⟩,⟨(R u26 Z2975 26),Z6712,(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4244,(R Z7564 u88 88),(R u65 Z437 65)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R (R Z6177 u82 82) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3215,(R Z6954 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z697 u30 30),(R Z4644 u124 124),Z7846,(R Z697 u30 30)⟩,⟨(R u94 Z1645 94),Z5603,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2546 49),Z6346,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩,⟨⟨Z964,(R Z4962 u76 76),Z964,Z964⟩,⟨(R u102 Z1959 102),Z5832,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2774 u38 38),Z6571,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3649,(R Z7228 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4062 u76 76),Z7486,(R u100 Z183 100)⟩,⟨Z1189,Z5168,Z1189,Z1189⟩,⟨Z2218,(R Z6076 u104 104),Z2218,Z2218⟩,⟨(R u63 Z3025 63),Z6767,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z481,Z4350,Z7649,Z481⟩,⟨Z1411,(R Z5308 u124 124),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6208 u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7040 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4678,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5648 u124 124),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2598 49),(R Z6391 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7169,Z3465,Z3465⟩⟩,⟨⟨Z981,(R Z5007 u76 76),Z981,Z981⟩,⟨Z1983,(R Z5851 u106 106),Z1983,Z1983⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3710,(R (R Z7275 u82 82) u104 104),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R Z7283 u82 82),(R u1 Z4 1)⟩,⟨Z986,(R Z5030 u76 76),Z986,Z986⟩,⟨Z2016,Z5856,Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6616,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4092 u76 76),(R Z7498 u88 88),(R u1 Z211 1)⟩,⟨Z1200,(R Z5175 u106 106),Z1200,Z1200⟩,⟨Z2237,Z6087,Z2237,Z2237⟩,⟨(R u127 Z3061 127),Z6791,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4360,(R Z7670 u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5432,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7047 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4694,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R Z5661 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z6402,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R (R Z7174 u82 82) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7316 u88 88),(R u65 Z32 65)⟩,⟨Z1023,(R Z5048 u76 76),Z1023,Z1023⟩,⟨Z2086,Z5956,Z2086,Z2086⟩,⟨Z2896,Z6659,Z2896,Z2896⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4144,(R Z7527 u88 88),(R u102 (R u72 Z288 72) 102)⟩,⟨(R u26 Z1296 26),Z5214,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u100 Z2273 100),Z6111,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3125 63),(R Z6894 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z587,Z4468,Z7758,Z587⟩,⟨(R u94 Z1482 94),Z5463,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2509 49),Z6248,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7082 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4906 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1859 100),(R (R Z5736 u106 106) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2679 100),Z6456,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3575,(R Z7194 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7387,(R u65 Z70 65)⟩,⟨(R u22 Z1083 22),(R Z5071 u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2138,Z6019,Z2138,Z2138⟩,⟨(R u113 Z2947 113),Z6692,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4210,(R (R Z7551 u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1364,Z5257,Z1364,Z1364⟩,⟨Z2348,Z6159,Z2348,Z2348⟩,⟨Z3185,Z6929,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R Z7822 u104 104),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5500,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6302,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7102,Z3317,Z3317⟩⟩,⟨⟨Z922,(R Z4933 u76 76),Z922,Z922⟩,⟨(R u102 Z1900 102),(R (R Z5821 u106 106) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2733 113),Z6551,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R (R Z7211 u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z7421,Z141⟩,⟨Z1168,(R Z5131 u106 106),Z1168,Z1168⟩,⟨Z2154,(R Z6046 u88 88),Z2154,Z2154⟩,⟨Z2986,(R Z6748 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4322,Z7596,(R u65 Z449 65)⟩,⟨(R u26 Z1398 26),(R Z5294 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2378,(R Z6186 u82 82),Z2378,Z2378⟩,⟨Z3220,Z6980,Z3220,Z3220⟩⟩,⟨⟨(R u94 Z716 94),(R Z4656 u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5628,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6367 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,Z7151,Z3432,Z3432⟩⟩,⟨⟨Z970,(R (R Z4984 u76 76) u106 106),Z970,Z970⟩,⟨(R u102 Z1970 102),(R Z5840 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2791 102),Z6584,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3680,(R Z7235 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7287 u82 82),(R u1 Z18 1)⟩,⟨Z990,(R Z5035 u76 76),Z990,Z990⟩,⟨(R Z2025 u104 104),(R Z5860 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2865,Z6624,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z226 65),(R Z4100 u76 76),(R Z7503 u88 88),(R u65 Z226 65)⟩,⟨Z1273,Z5179,Z1273,Z1273⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3080,(R (R Z6799 u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z519 15),Z4368,Z7679,(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5442,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨Z2471,(R Z6221 u82 82),Z2471,Z2471⟩,⟨(R u127 Z3254 127),(R Z7051 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4704 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),Z5702,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7180 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,Z7331,(R u1 Z38 1)⟩,⟨Z1063,(R Z5053 u76 76),Z1063,Z1063⟩,⟨Z2107,Z5970,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),Z6667,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4163 u106 106),(R Z7534 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u26 Z1303 26),Z5219,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2301,Z6120,Z2301,Z2301⟩,⟨(R u63 Z3140 63),(R Z6902 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z591,Z4492,Z7765,Z591⟩,⟨(R u94 Z1536 94),(R Z5486 u124 124),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2517 49),(R Z6268 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3270 63),(R Z7087 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R Z4914 u76 76) u106 106),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5740,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2686,Z6476,Z2686,Z2686⟩,⟨Z3591,(R Z7198 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,Z7396,(R u1 Z102 1)⟩,⟨(R u22 Z1092 22),(R Z5095 u106 106),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2142,Z6026,Z2142,Z2142⟩,⟨(R u113 Z2956 113),Z6702,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R Z4228 u106 106),(R Z7557 u88 88),Z406⟩,⟨Z1375,Z5263,Z1375,Z1375⟩,⟨Z2354,Z6164,Z2354,Z2354⟩,⟨(R Z3200 u30 30),(R Z6939 u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z676,(R Z4623 u106 106),(R Z7829 u104 104),Z676⟩,⟨Z1606,(R Z5504 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6331,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7109,Z3321,Z3321⟩⟩,⟨⟨Z943,(R Z4953 u76 76),Z943,Z943⟩,⟨Z1911,Z5825,Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6558,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R Z7215 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3882,Z7451,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1177 u88 88),Z5144,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),(R Z6752 u82 82),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z459,Z4340,Z7625,Z459⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨(R u102 Z2388 102),(R Z6198 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,Z7028,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),(R Z4660 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5635 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R Z7157 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z974,(R (R Z4989 u76 76) u124 124),Z974,Z974⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5844 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2806,Z6592,Z2806,Z2806⟩,⟨Z3692,(R Z7253 u82 82),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7292 u82 82),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z5039 u76 76) u106 106),Z1006,Z1006⟩,⟨Z2038,(R Z5869 u124 124),Z2038,Z2038⟩,⟨Z2875,(R Z6632 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),(R Z7507 u88 88),(R u65 Z239 65)⟩,⟨(R Z1282 u90 90),Z5187,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,Z6099,Z2248,Z2248⟩,⟨Z3091,Z6817,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4440,Z7737,(R u79 Z551 79)⟩,⟨(R Z1468 u30 30),(R Z5452 u124 124),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2477,(R Z6227 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3258 127),Z7062,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4714 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5726,Z1817,Z1817⟩,⟨Z2652,Z6428,Z2652,Z2652⟩,⟨Z3553,(R Z7184 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,Z7356,(R u1 Z43 1)⟩,⟨(R Z1071 u86 86),Z5058,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2125,Z5995,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6675,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4176,(R Z7541 u88 88),(R u79 Z341 79)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5244,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2318,Z6132,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6909 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R Z7781 u104 104),(R u15 Z634 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5491 u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2526 113),Z6283,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R Z7091 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4922 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨Z2700,Z6488,Z2700,Z2700⟩,⟨Z3596,(R (R Z7202 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R Z7402 u88 88),(R u65 Z117 65)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5100 u124 124),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨Z2966,Z6707,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),Z4240,(R Z7561 u88 88),(R u1 Z424 1)⟩,⟨Z1389,Z5267,Z1389,Z1389⟩,⟨Z2361,(R Z6170 u82 82),Z2361,Z2361⟩,⟨Z3211,Z6945,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u30 30),Z4634,Z7839,(R Z694 u30 30)⟩,⟨(R Z1630 u30 30),(R Z5508 u124 124),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2543 49),Z6338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R Z7130 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z952,(R (R Z4959 u76 76) u106 106),Z952,Z952⟩,⟨(R u102 Z1956 102),Z5829,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u22 Z2757 22),Z6566,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3644,(R Z7222 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4052 u76 76),Z7481,(R u100 Z177 100)⟩,⟨(R u22 Z1183 22),(R Z5165 u106 106),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2214,Z6068,Z2214,Z2214⟩,⟨(R u63 Z3019 63),(R Z6762 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z474,(R Z4344 u106 106),Z7632,Z474⟩,⟨(R u26 Z1408 26),Z5304,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2397 u106 106),(R Z6203 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),(R Z7037 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4668 u106 106) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5643,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2594,(R Z6383 u88 88),Z2594,Z2594⟩,⟨Z3458,Z7163,Z3458,Z3458⟩⟩,⟨⟨Z978,(R Z5004 u76 76),Z978,Z978⟩,⟨Z1978,(R (R Z5848 u106 106) u124 124),Z1978,Z1978⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,(R Z7264 u82 82),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5043 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5898 u88 88),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2881,(R Z6648 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u72 Z275 72),Z4124,(R Z7511 u88 88),(R u72 Z275 72)⟩,⟨Z1287,Z5191,Z1287,Z1287⟩,⟨Z2255,(R Z6104 u82 82),Z2255,Z2255⟩,⟨Z3095,Z6878,Z3095,Z3095⟩⟩,⟨⟨Z579,Z4454,(R Z7753 u104 104),Z579⟩,⟨(R u94 Z1478 94),Z5459,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2502 u104 104),Z6236,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3262 127),Z7069,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4724 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1852 100),(R Z5730 u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2670 u36 36),Z6440,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3566,(R (R Z7188 u82 82) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7374,(R u65 Z63 65)⟩,⟨(R u22 Z1077 22),(R Z5066 u106 106),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2133 u106 106),(R Z6002 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),Z6683,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4188,(R (R Z7546 u88 88) u104 104),(R u72 Z380 72)⟩,⟨Z1343,(R Z5251 u106 106),Z1343,Z1343⟩,⟨Z2343,(R Z6144 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6913 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4536,Z7807,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5496,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6290,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z7095,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4929 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),Z5751,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2719 49),Z6536,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R (R Z7207 u82 82) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R Z7407 u88 88),(R u65 Z128 65)⟩,⟨Z1150,Z5123,Z1150,Z1150⟩,⟨Z2150,Z6038,Z2150,Z2150⟩,⟨Z2977,(R Z6731 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4246 u124 124),(R Z7565 u88 88),(R u65 Z440 65)⟩,⟨Z1394,(R Z5290 u124 124),Z1394,Z1394⟩,⟨(R Z2370 u38 38),(R (R Z6178 u82 82) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3216 94),(R Z6956 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u94 Z705 94),Z4648,Z7848,(R u94 Z705 94)⟩,⟨(R Z1657 u88 88),Z5604,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),(R Z6350 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩,⟨⟨Z965,(R Z4963 u76 76),Z965,Z965⟩,⟨(R u102 Z1960 102),(R Z5833 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2781,Z6572,Z2781,Z2781⟩,⟨Z3651,(R Z7229 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),(R Z4064 u76 76),Z7488,(R u100 (R u72 Z186 72) 100)⟩,⟨Z1191,(R Z5170 u124 124),Z1191,Z1191⟩,⟨Z2223,Z6079,Z2223,Z2223⟩,⟨(R u63 Z3030 63),(R Z6772 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4352,Z7650,(R (R Z506 u76 76) u90 90)⟩,⟨Z1412,Z5309,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7041 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4680,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5649,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2610 49),(R Z6394 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7170,Z3467,Z3467⟩⟩,⟨⟨Z982,(R Z5008 u76 76),Z982,Z982⟩,⟨Z1984,(R (R Z5852 u106 106) u124 124),Z1984,Z1984⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R (R Z7276 u82 82) u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7284 u82 82),(R u1 Z6 1)⟩,⟨Z987,(R Z5031 u76 76),Z987,Z987⟩,⟨Z2019,Z5857,Z2019,Z2019⟩,⟨Z2855,Z6619,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4094 u76 76) u106 106),(R Z7499 u88 88),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5176 u106 106) u124 124),Z1235,Z1235⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R Z6793 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4362 u124 124),(R Z7671 u104 104),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5436 u106 106),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7048 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4696,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R Z5688 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6404,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R Z7175 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7317 u88 88),(R u65 Z34 65)⟩,⟨(R u22 Z1025 22),(R Z5050 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2095,(R Z5962 u82 82),Z2095,Z2095⟩,⟨(R Z2906 u104 104),Z6660,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,Z4148,(R Z7529 u88 88),Z300⟩,⟨(R u26 Z1297 26),(R Z5215 u106 106),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6114 u88 88),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3126 63),Z6898,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z588,Z4472,Z7761,Z588⟩,⟨Z1499,(R Z5481 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6256,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z7083 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z4908 u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u100 Z1860 100),(R Z5737 u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2680,Z6460,Z2680,Z2680⟩,⟨Z3578,(R (R Z7195 u82 82) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7389,Z88⟩,⟨(R u22 Z1086 22),Z5072,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2139,Z6020,Z2139,Z2139⟩,⟨(R u113 Z2952 113),Z6695,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4212,(R Z7552 u88 88),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1366,Z5260,Z1366,Z1366⟩,⟨Z2349,Z6160,Z2349,Z2349⟩,⟨Z3194,Z6930,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4548 u124 124),(R Z7824 u104 104),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5501 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6310,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7104,Z3318,Z3318⟩⟩,⟨⟨Z925,(R Z4934 u76 76),Z925,Z925⟩,⟨(R u102 Z1901 102),(R Z5822 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),Z6552,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R Z7212 u82 82) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3879,Z7429,(R (R Z163 u8 8) u36 36)⟩,⟨Z1171,Z5140,Z1171,Z1171⟩,⟨Z2155,(R Z6048 u88 88),Z2155,Z2155⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6749 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4326,Z7604,(R u65 Z450 65)⟩,⟨Z1400,(R Z5295 u106 106),Z1400,Z1400⟩,⟨(R u102 Z2382 102),(R Z6194 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3221 94),Z6999,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4657 u106 106),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5631,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6368 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3433,(R Z7152 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z971,(R Z4986 u76 76),Z971,Z971⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5841 u106 106) u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6587,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3689,(R Z7236 u82 82),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7289 u82 82),(R u65 Z19 65)⟩,⟨Z992,(R (R Z5036 u76 76) u106 106),Z992,Z992⟩,⟨(R Z2027 u104 104),Z5863,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2866,Z6625,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u76 76),(R Z7504 u88 88),(R u65 Z227 65)⟩,⟨Z1274,Z5183,Z1274,Z1274⟩,⟨Z2243,Z6094,Z2243,Z2243⟩,⟨Z3085,(R Z6802 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z524 15),Z4424,Z7680,(R u15 Z524 15)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨Z2472,(R Z6222 u82 82),Z2472,Z2472⟩,⟨(R u127 Z3255 127),(R Z7052 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R Z5703 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z6416,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,(R (R Z7181 u82 82) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,Z7338,(R u1 Z39 1)⟩,⟨Z1064,(R (R Z5054 u76 76) u124 124),Z1064,Z1064⟩,⟨Z2108,(R Z5973 u88 88),Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),Z6668,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4164 u106 106),(R Z7535 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u26 Z1304 26),(R Z5220 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2302,Z6122,Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4496,Z7766,Z618⟩,⟨(R u94 Z1542 94),(R Z5488 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2518 49),Z6272,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4917 u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5741 u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2689 100),Z6480,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3593,(R Z7199 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7398 u88 88),(R u1 Z104 1)⟩,⟨(R u22 Z1095 22),Z5097,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2143,Z6027,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4230,(R Z7558 u88 88),(R u1 Z414 1)⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨Z2355,Z6166,Z2355,Z2355⟩,⟨(R Z3201 u30 30),Z6941,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,(R Z4624 u106 106),(R Z7832 u104 104),Z689⟩,⟨(R Z1627 u30 30),Z5505,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2540 113),Z6332,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7113,Z3324,Z3324⟩⟩,⟨⟨Z948,(R Z4954 u76 76),Z948,Z948⟩,⟨Z1917,(R Z5826 u124 124),Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z6559,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7217 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3883,(R Z7469 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1179 u88 88),Z5145,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z6063,Z2191,Z2191⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6757 u82 82) u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z463,(R Z4341 u106 106),Z7626,Z463⟩,⟨(R u26 Z1405 26),Z5300,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2389 102),(R Z6199 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),Z7029,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4662 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R (R Z5636 u106 106) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z7158,Z3452,Z3452⟩⟩,⟨⟨Z975,(R (R Z4995 u76 76) u106 106),Z975,Z975⟩,⟨(R u102 Z1975 102),(R (R Z5845 u106 106) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2814 63),Z6595,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,(R Z7254 u82 82),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7293 u88 88),(R u65 Z23 65)⟩,⟨Z1016,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1016,Z1016⟩,⟨(R (R Z2051 u36 36) u38 38),Z5870,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2876,(R Z6636 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z244,(R (R Z4116 u76 76) u124 124),(R Z7508 u88 88),Z244⟩,⟨(R Z1283 u90 90),(R Z5188 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2249,Z6100,Z2249,Z2249⟩,⟨Z3092,Z6826,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),(R Z4444 u106 106),Z7740,(R u79 Z555 79)⟩,⟨(R Z1469 u30 30),Z5456,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2478,(R Z6230 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z7063,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4716 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1846 100),Z5727,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2658,Z6432,Z2658,Z2658⟩,⟨Z3561,(R Z7185 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7357,(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),Z5061,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2128,Z5996,Z2128,Z2128⟩,⟨(R u49 Z2927 49),Z6676,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4178,(R Z7542 u88 88),(R u79 Z343 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5245 u124 124),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4524,Z7786,(R u79 Z645 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5492 u106 106) u124 124),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2527 113),Z6284,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),(R Z7092 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4924 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1885,(R Z5748 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z6490,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R (R Z7203 u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R Z7403 u88 88),(R u65 Z118 65)⟩,⟨Z1129,Z5101,Z1129,Z1129⟩,⟨Z2147,(R Z6034 u82 82),Z2147,Z2147⟩,⟨Z2968,Z6708,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R Z7562 u88 88),(R u1 Z426 1)⟩,⟨Z1390,(R Z5285 u106 106),Z1390,Z1390⟩,⟨Z2364,(R Z6172 u82 82),Z2364,Z2364⟩,⟨(R u94 Z3212 94),(R Z6947 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4636,Z7842,(R Z695 u30 30)⟩,⟨Z1631,Z5600,Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z6340,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩,⟨⟨Z960,(R Z4960 u76 76),Z960,Z960⟩,⟨(R u102 Z1957 102),(R Z5830 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u22 Z2766 22),Z6567,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3645,(R Z7224 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4054 u76 76),Z7482,(R u72 Z179 72)⟩,⟨(R u22 Z1184 22),Z5166,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2215,Z6071,Z2215,Z2215⟩,⟨(R u63 Z3023 63),(R Z6763 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4346,Z7646,(R u26 Z475 26)⟩,⟨(R u26 Z1409 26),(R Z5305 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2401,(R Z6204 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3238 63),(R Z7038 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4672 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5644,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6384 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7165,Z3460,Z3460⟩⟩,⟨⟨Z979,(R (R Z5005 u76 76) u106 106),Z979,Z979⟩,⟨Z1980,(R Z5849 u106 106),Z1980,Z1980⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,(R Z7269 u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7311 u88 88),(R u65 Z28 65)⟩,⟨(R Z1020 u82 82),(R Z5044 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u38 38),Z5942,(R (R (R Z2056 u8 8) u36 36) u38 38),(R (R (R Z2056 u8 8) u36 36) u38 38)⟩,⟨Z2883,(R Z6652 u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4130,(R (R Z7524 u88 88) u104 104),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u26 Z1290 26),(R Z5192 u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2258,Z6106,Z2258,Z2258⟩,⟨Z3096,Z6881,Z3096,Z3096⟩⟩,⟨⟨Z580,Z4456,Z7754,Z580⟩,⟨(R u94 Z1479 94),Z5460,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2503,(R Z6240 u88 88),Z2503,Z2503⟩,⟨(R u127 Z3263 127),Z7077,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4728,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1853 100),(R Z5733 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2671 u36 36),Z6442,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3569,(R Z7189 u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7380 u104 104),(R u65 Z65 65)⟩,⟨(R u22 Z1079 22),Z5067,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2134 u106 106),Z6011,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),Z6684,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u72 Z390 72),Z4194,(R (R Z7547 u88 88) u104 104),(R u72 Z390 72)⟩,⟨Z1355,Z5254,Z1355,Z1355⟩,⟨Z2344,Z6151,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6914 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4538,Z7811,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5497 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6292,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7097,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4930 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5817 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2727 113),Z6539,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R Z7408 u88 88),(R u65 Z129 65)⟩,⟨Z1153,Z5124,Z1153,Z1153⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R u26 Z2978 26),Z6735,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4248 u124 124),(R Z7566 u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1395 26),Z5291,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2374 u38 38),(R (R Z6179 u82 82) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3217,(R Z6957 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u94 Z711 94),(R Z4650 u106 106),Z7851,(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5605,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6354 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,Z7139,Z3380,Z3380⟩⟩,⟨⟨Z966,(R (R Z4964 u76 76) u124 124),Z966,Z966⟩,⟨(R u102 Z1967 102),Z5834,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),(R Z6576 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3661,(R (R Z7231 u82 82) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,(R Z4072 u76 76),(R Z7489 u88 88),Z194⟩,⟨(R u22 Z1193 22),(R Z5172 u106 106),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2229,Z6080,Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6775,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4354,Z7651,(R (R Z507 u76 76) u106 106)⟩,⟨Z1413,(R Z5310 u124 124),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4684,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5650 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z6395 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩,⟨⟨Z983,(R Z5009 u76 76),Z983,Z983⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,(R (R Z7277 u82 82) u104 104),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7285 u82 82),(R u1 Z7 1)⟩,⟨Z988,(R Z5032 u76 76),Z988,Z988⟩,⟨Z2022,(R Z5858 u124 124),Z2022,Z2022⟩,⟨Z2859,Z6620,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4096 u76 76) u106 106),(R Z7500 u88 88),(R u65 Z221 65)⟩,⟨(R u26 Z1236 26),(R Z5177 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z6794 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4364 u124 124),Z7677,Z512⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5439,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨Z2454,(R Z6219 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7049 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4698,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1796 100),(R Z5689 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z7176 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R Z7318 u88 88),Z35⟩,⟨(R u22 Z1026 22),(R Z5051 u76 76),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2099,(R Z5963 u82 82),Z2099,Z2099⟩,⟨(R Z2907 u88 88),Z6663,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z4160,(R Z7530 u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1298 26),Z5216,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2295,(R Z6116 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z589,Z4484,Z7762,Z589⟩,⟨(R u94 Z1529 94),Z5484,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z7085 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4910 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1864 100),Z5738,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2683 100),(R Z6468 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3579,(R Z7196 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,Z7392,(R u1 Z91 1)⟩,⟨(R u22 Z1088 22),Z5089,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨(R u113 Z2953 113),Z6696,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4222,(R Z7553 u88 88),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1369,(R Z5261 u106 106),Z1369,Z1369⟩,⟨Z2351,Z6162,Z2351,Z2351⟩,⟨Z3198,(R Z6932 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z669,Z4552,(R Z7825 u104 104),Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5502,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6314,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩,⟨⟨Z940,(R (R Z4935 u76 76) u124 124),Z940,Z940⟩,⟨(R u102 Z1905 102),Z5823,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),Z6555,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R (R Z7213 u82 82) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3880,Z7432,(R (R Z164 u8 8) u36 36)⟩,⟨Z1174,(R Z5141 u106 106),Z1174,Z1174⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6750 u82 82) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4328,(R Z7616 u104 104),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5296 u106 106) u124 124),Z1401,Z1401⟩,⟨(R u102 Z2383 102),(R Z6195 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3222 94),(R Z7017 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z719,(R Z4658 u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6371 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R Z7155 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z972,(R Z4987 u76 76),Z972,Z972⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5842 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6588,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3690,(R Z7237 u82 82),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3745,(R Z7290 u82 82),(R u65 Z20 65)⟩,⟨Z1004,(R (R Z5037 u76 76) u106 106),Z1004,Z1004⟩,⟨(R Z2028 u104 104),(R Z5864 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,Z6627,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),(R Z4108 u76 76),(R (R Z7505 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1277,Z5184,Z1277,Z1277⟩,⟨Z2245,Z6095,Z2245,Z2245⟩,⟨Z3086,(R Z6803 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4428,Z7681,(R u15 Z531 15)⟩,⟨Z1464,(R Z5447 u106 106),Z1464,Z1464⟩,⟨Z2475,(R Z6224 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3256 127),(R Z7054 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4710,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),(R Z5705 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2645,Z6420,Z2645,Z2645⟩,⟨Z3540,(R Z7182 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7340,(R u1 Z41 1)⟩,⟨Z1069,(R Z5055 u76 76),Z1069,Z1069⟩,⟨Z2121,Z5982,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),Z6669,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4168,(R Z7537 u88 88),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u26 Z1308 26),Z5221,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2303,Z6130,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R Z6905 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4500,Z7768,(R u15 Z621 15)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5489 u106 106),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2524 49),Z6276,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z7089 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4918 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5743,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2692 100),Z6482,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3594,(R Z7200 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R Z7399 u88 88),(R u65 Z115 65)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5098,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2144,Z6030,Z2144,Z2144⟩,⟨Z2961,Z6704,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4236,(R Z7559 u88 88),(R u1 Z415 1)⟩,⟨Z1381,Z5265,Z1381,Z1381⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨(R Z3203 u30 30),Z6943,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),Z4628,Z7835,(R Z692 u30 30)⟩,⟨(R Z1628 u30 30),(R Z5506 u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2541,Z6335,Z2541,Z2541⟩,⟨Z3325,Z7116,Z3325,Z3325⟩⟩,⟨⟨Z949,(R Z4955 u76 76),Z949,Z949⟩,⟨Z1923,Z5827,Z1923,Z1923⟩,⟨Z2750,Z6560,Z2750,Z2750⟩,⟨Z3641,(R Z7218 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3885,(R Z7472 u104 104),(R u72 Z173 72)⟩,⟨(R Z1180 u88 88),(R Z5146 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2192,Z6064,Z2192,Z2192⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z6760 u82 82),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4342 u106 106),Z7630,(R u26 Z471 26)⟩,⟨(R u26 Z1406 26),(R Z5301 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2390,(R Z6200 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z7030,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4664 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5637 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),(R Z6379 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩,⟨⟨Z976,(R Z4998 u76 76),Z976,Z976⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5846 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2815 63),Z6596,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R Z7255 u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7305,(R u65 Z24 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5041 u76 76) u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),(R Z5871 u124 124),(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨Z2878,(R Z6640 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z247,(R Z4120 u76 76),(R Z7509 u88 88),Z247⟩,⟨(R Z1285 u90 90),Z5189,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,(R Z6102 u82 82),Z2252,Z2252⟩,⟨Z3093,(R Z6866 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z556 79),Z4448,Z7744,(R u79 Z556 79)⟩,⟨(R Z1470 u30 30),(R Z5457 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2479,(R Z6231 u82 82),Z2479,Z2479⟩,⟨(R u127 Z3260 127),Z7067,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨(R u100 Z1847 100),Z5728,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2665,Z6436,Z2665,Z2665⟩,⟨Z3563,(R Z7186 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7359,(R u1 Z45 1)⟩,⟨(R Z1074 u86 86),Z5062,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2130 u106 106),Z5998,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2929 49),Z6679,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4180,(R Z7544 u88 88),(R u79 Z344 79)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5247,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨(R u127 Z3163 127),(R Z6911 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4528 u106 106),(R Z7802 u104 104),(R u79 Z646 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5493 u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),Z6286,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),(R Z7093 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4925 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),Z5749,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6492,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R (R Z7205 u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R (R Z7404 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1130,Z5116,Z1130,Z1130⟩,⟨Z2148,(R Z6035 u82 82),Z2148,Z2148⟩,⟨Z2971,Z6711,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z434 65),Z4243,(R Z7563 u88 88),(R u65 Z434 65)⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨Z2367,(R Z6174 u82 82),Z2367,Z2367⟩,⟨(R u94 Z3213 94),(R (R Z6952 u88 88) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z696 u30 30),Z4640,Z7844,(R Z696 u30 30)⟩,⟨(R u94 Z1644 94),(R Z5601 u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2545 49),Z6342,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩,⟨⟨Z961,(R Z4961 u76 76),Z961,Z961⟩,⟨(R u102 Z1958 102),Z5831,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u22 Z2768 22),Z6568,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3647,(R Z7225 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),(R Z4056 u76 76),Z7485,(R u100 (R u72 Z180 72) 100)⟩,⟨(R u22 Z1186 22),Z5167,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2217,Z6072,Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R Z6765 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4348,Z7647,(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),Z5307,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6206 u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4676,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),Z5647,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6388 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7166,Z3462,Z3462⟩⟩,⟨⟨Z980,(R Z5006 u76 76),Z980,Z980⟩,⟨Z1981,(R (R Z5850 u106 106) u124 124),Z1981,Z1981⟩,⟨(R u127 Z2840 127),(R Z6604 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3707,(R (R Z7273 u82 82) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R (R Z7313 u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R (R Z5045 u76 76) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2083,Z5943,Z2083,Z2083⟩,⟨Z2884,Z6655,Z2884,Z2884⟩⟩,⟨⟨(R u72 Z284 72),Z4132,(R Z7525 u88 88),(R u72 Z284 72)⟩,⟨(R u26 Z1291 26),Z5210,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2261,Z6108,Z2261,Z2261⟩,⟨Z3097,(R Z6884 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z581,Z4458,Z7755,Z581⟩,⟨(R u94 Z1480 94),Z5461,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2504 u104 104),Z6242,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,Z7080,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z764 15),(R Z4732 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1854 100),(R Z5734 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2672 u36 36),Z6446,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,(R Z7190 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7381 u104 104),(R u65 Z66 65)⟩,⟨(R u22 Z1080 22),Z5069,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2135,Z6015,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6688,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4202,(R (R Z7548 u88 88) u104 104),(R (R u72 Z400 72) u88 88)⟩,⟨Z1356,Z5255,Z1356,Z1356⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨Z3175,(R Z6915 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4540,Z7814,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5498,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6294 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z7098,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u26 (R u22 Z875 22) 26),(R Z4931 u76 76),(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z1897,(R Z5818 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R (R Z7209 u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R Z7409 u88 88),(R u65 Z130 65)⟩,⟨Z1154,(R Z5125 u124 124),Z1154,Z1154⟩,⟨Z2152,Z6042,Z2152,Z2152⟩,⟨(R u26 Z2981 26),Z6736,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4318,Z7573,(R u65 Z446 65)⟩,⟨(R u26 Z1396 26),(R Z5292 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2376 102),(R Z6182 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u94 Z3218 94),(R Z6958 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4652 u106 106),Z7852,(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5606 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3415,Z7144,Z3415,Z3415⟩⟩,⟨⟨Z967,(R Z4965 u76 76),Z967,Z967⟩,⟨(R u102 Z1968 102),(R Z5838 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2787 102),Z6580,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3663,(R Z7232 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4076 u76 76),(R (R Z7494 u88 88) u104 104),(R u1 Z200 1)⟩,⟨(R u22 Z1195 22),(R Z5173 u106 106),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2230,Z6083,Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6776,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4356,Z7658,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1414,Z5311,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7044 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4688 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),Z5651,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6398 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7172,Z3500,Z3500⟩⟩,⟨⟨Z984,(R (R Z5010 u76 76) u124 124),Z984,Z984⟩,⟨Z1990,Z5854,Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6612,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7279 u82 82),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33726 ok33726)
