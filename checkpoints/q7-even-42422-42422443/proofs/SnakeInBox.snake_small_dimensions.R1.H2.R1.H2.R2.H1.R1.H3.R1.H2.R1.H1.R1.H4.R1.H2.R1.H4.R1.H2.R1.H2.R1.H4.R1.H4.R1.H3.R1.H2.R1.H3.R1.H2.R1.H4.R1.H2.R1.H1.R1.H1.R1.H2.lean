import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244397) (lf 1044936275868319800) (lf 90117)) (node (lf 2214797329) (lf 1008889885857677336) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 105015708942348) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105316) (lf 1098999264485212168) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 84122371432583) (lf 837759151358033948) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 1008906378532012072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407790235) (lf 6376063012) (lf 138003407790235) (lf 138003407790235)) (node (lf 1711438235534573684) (lf 747678909252026388) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 131955086458932) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315693637) (lf 115455096930372) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 97862440861732) (lf 3211529) (lf 3211529))) (node (node (lf 1946378251) (lf 8264843985735028801552) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768159698950) (lf 1080977173957705806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 747672307484426248) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 945847188461338662) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3473785) (lf 134148203937860) (lf 1204363)) (node (lf 417827) (lf 8265123213309972791320) (lf 417827) (lf 417827)) (node (lf 5973254165) (lf 127550328922124) (lf 5973254165) (lf 5973254165)) (node (lf 16577781943) (lf 4563697676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206973497100812292) (lf 13690757160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 63225878470707) (lf 117661435084840) (lf 63225878470707) (lf 63225878470707)) (node (lf 1135030266232520860) (lf 945860936248999974) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007735) (lf 7305739396888977145876) (lf 1007735) (lf 1007735))) (node (node (lf 85772108734610) (lf 123151745310784) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023593) (lf 8265069186607118663734) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 134155384815684) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 7248314404) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 963849490866372624) (lf 1286173) (lf 1286173)) (node (lf 12175328513094792527882) (lf 8855446074954330406990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 74771354386440) (lf 1974385) (lf 1974385)) (node (lf 3342663) (lf 1098979471933243434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 10939293748) (lf 1099005860212703320) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 819740898383806492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211661586583) (lf 1004411578487455764) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 1098976173398310924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 981880387217866798) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 1117024657037197352) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585337444088922144) (lf 12818513962) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 945837291514511380) (lf 2023647) (lf 2023647))) (node (node (lf 12282159251) (lf 117661435977814) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 8855446063959214129210) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044900) (lf 1099000918181838922) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 134148204101668) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084564) (lf 9298167898639304491024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478159274122) (lf 122604673597448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 9002758780282980319240) (lf 7852679219) (lf 7852679219)) (node (lf 3424597) (lf 97863783186482) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 1116982327450206224) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 8265069172313467502620) (lf 31338833158153) (lf 31338833158153)) (node (lf 8120901657) (lf 105014500835364) (lf 8120901657) (lf 8120901657)) (node (lf 8255332411) (lf 828743699055018004) (lf 8255332411) (lf 8255332411))) (node (node (lf 1543675923) (lf 113260637044788) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 100059853537332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 101161445654584) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 91264028819492) (lf 17249050849) (lf 17249050849))) (node (node (lf 84628054252200188107194376) (lf 1117012567442522202) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705568800) (lf 1080981565829988416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 14966161496) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7748461264554416341030) (lf 3162419) (lf 3162419))) (node (node (lf 1826977) (lf 819738698689445912) (lf 1826977) (lf 1826977)) (node (lf 13893214353) (lf 122604674023432) (lf 13893214353) (lf 13893214353)) (node (lf 8121131123) (lf 828737105475076104) (lf 8121131123) (lf 8121131123)) (node (lf 3473761) (lf 120958627643448) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 1098987168514752580) (lf 155659)) (node (lf 6509830161) (lf 927853683625541656) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 14965833740) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 81366276538380) (lf 8121147447) (lf 8121147447))) (node (node (lf 684626317392527492) (lf 112161126055964) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452239) (lf 112162668757032) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029609626) (lf 12818677796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 81368424202260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946329107) (lf 112162669617210) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558553) (lf 1135020364117164084) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 14965997636) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1098976173398310948) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 963849490866176016) (lf 6107127827) (lf 6107127827)) (node (lf 8486466157489704943750) (lf 1117010369023246422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 74774038544392) (lf 7449927727) (lf 7449927727)) (node (lf 3547567) (lf 1098969576328855590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1099005860212703300) (lf 1597587)) (node (lf 55528894308389) (lf 9150666008041444212760) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531287650886631444) (lf 134155384815628) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 66528306077785) (lf 7248052236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 123151745089571) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 138552156323880) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 120959098208294) (lf 794719) (lf 794719)) (node (lf 974943) (lf 990893083023835156) (lf 974943) (lf 974943))) (node (node (lf 1237015) (lf 131948912074816) (lf 1237015) (lf 1237015)) (node (lf 12416630936) (lf 112162668806202) (lf 12416630936) (lf 12416630936)) (node (lf 16040911015) (lf 108858027212870) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 115454627168292) (lf 3375389) (lf 3375389))) (node (node (lf 10477894764999764770828) (lf 1116971880478670864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129206509478091) (lf 8855446079352376918102) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792662171752) (lf 120955406155784) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260747) (lf 7248478250) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 927827290380304412) (lf 127005875364007) (lf 127005875364007)) (node (lf 999917328870719638) (lf 945837291984273428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 1044936275599491084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 927837185984856110) (lf 64325255864341) (lf 64325255864341)) (node (lf 141302345474209) (lf 105015306387506) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067577) (lf 120956211888148) (lf 8658067577) (lf 8658067577))) (node (node (lf 14429905047) (lf 123158993305667) (lf 14429905047) (lf 14429905047)) (node (lf 2072733) (lf 123158993305664) (lf 2072733) (lf 2072733)) (node (lf 13282196226605860028456) (lf 122610312167506) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309863) (lf 909818389160345638) (lf 3309863) (lf 3309863))) (node (node (lf 778273) (lf 8264843990133075312664) (lf 778273) (lf 778273)) (node (lf 43435743043599) (lf 860285394489851912) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 909801896485928968) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 120958225154098) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 89620398735384) (lf 13356032135) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 95661806960680) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12765696389844703002698) (lf 105015306240036) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599003) (lf 120956211462164) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422773267) (lf 123156241842228) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 102258876825652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 122607895248952) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 91265370996772) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 1117015865977405536) (lf 88520954912905) (lf 88520954912905)) (node (lf 614467) (lf 1080983764853276736) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 127558315901032) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 828753598149492774) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1008889885857579032) (lf 1826971) (lf 1826971)) (node (lf 1843405) (lf 122604674187272) (lf 1843405) (lf 1843405)) (node (lf 8389599349) (lf 1044909887320522760) (lf 8389599349) (lf 8389599349)) (node (lf 3162467) (lf 891813887195267128) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 115454627168324) (lf 1138821)) (node (lf 15100813469) (lf 1080976070956417048) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 115455096930316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 81368424022028) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 4496719912) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 113254932676648) (lf 1974417) (lf 1974417)) (node (lf 139103053766861) (lf 134155384815652) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050869) (lf 6789203541226405904404) (lf 17249050869) (lf 17249050869))) (node (node (lf 1677893637) (lf 13691805760) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136281) (lf 918836590779252790) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274567) (lf 127556167467076) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 120958627545124) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 79169132593168) (lf 12550643867) (lf 12550643867)) (node (lf 1908873) (lf 1117015866581385312) (lf 1908873) (lf 1908873)) (node (lf 16175194319) (lf 666607516205088776) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 9003056034351061729318) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1044946171472969802) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 927827290380107804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48934106587207) (lf 122605478952980) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 91264028819468) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301739535) (lf 131952334995496) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 1080981565829988392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843423) (lf 122606687453222) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 891794094777991188) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 136347495456832) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1008908577555349562) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 108864469827654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 127550328864804) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 1008918476381487120) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129207314800843) (lf 9150666047623862812768) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 747672307753074696) (lf 16175194345) (lf 16175194345)) (node (lf 3408207) (lf 828760193877082162) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 89619861864464) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 1080949679992602652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510288983) (lf 120956211945492) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410315186360) (lf 14764507148) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971784716) (lf 102265520603188) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11363716797751741530132) (lf 1008901980485582894) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 876647) (lf 105015306551346) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 1044956069761974292) (lf 8658034801) (lf 8658034801))) (node (node (lf 48929945329673) (lf 138552156643452) (lf 48929945329673) (lf 48929945329673)) (node (lf 516155) (lf 963883575726948416) (lf 516155) (lf 516155)) (node (lf 136905372803301) (lf 1098993770618060882) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195179) (lf 801731997700866086) (lf 3195179) (lf 3195179))) (node (node (lf 188431) (lf 83567179005976) (lf 188431) (lf 188431)) (node (lf 13893198023) (lf 74773166587912) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 7305712368694143107080) (lf 16577880275) (lf 16577880275)) (node (lf 3359067) (lf 120958225317938) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541666164743) (lf 963859940656201752) (lf 22541666164743) (lf 22541666164743)) (node (lf 58827831894059) (lf 4295393320) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 12818350116) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 747678904822841364) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 138551552344116) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 119852807749684) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990851) (lf 1098979471933562936) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 1098969576328445988) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 684626311687372816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1728707) (lf 1117015860944044096) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 127556167499880) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 120957419683878) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 918834389742698520) (lf 1564815) (lf 1564815)) (node (lf 1843345) (lf 105013292728332) (lf 1843345) (lf 1843345)) (node (lf 8389566517) (lf 8560199052099731406856) (lf 8389566517) (lf 8389566517)) (node (lf 3309923) (lf 8560235107285029503032) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1098993765584617540) (lf 1138823)) (node (lf 1335331) (lf 8265105198911463276568) (lf 1335331) (lf 1335331)) (node (lf 7852417093) (lf 14965997580) (lf 7852417093) (lf 7852417093)) (node (lf 16712130743) (lf 91262015537164) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 10939269160) (lf 13624369291) (lf 13624369291)) (node (lf 63225610018867) (lf 131948912050216) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709890863261) (lf 1004403883113906214) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056891) (lf 8560090972305744085012) (lf 1056891) (lf 1056891))) (node (node (lf 86321931657363) (lf 113262784528448) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638497305) (lf 1080963973643763766) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986798663) (lf 7248535620) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 115454224400420) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 819734301314039824) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 1135043459230433400) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 747672307484622856) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 1098976173398310954) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1098999269451268178) (lf 2483134469)) (node (lf 56628003282983) (lf 85766202359836) (lf 56628003282983) (lf 56628003282983)) (node (lf 103366625961301253300994070) (lf 105013293121556) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445145505848) (lf 828760191729549324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956871) (lf 95668450885678) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 1080983764853276712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843297) (lf 12818350122) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 1044916484390289428) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 113263389204558) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 981896881435787322) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642341) (lf 1004418179181199434) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522847) (lf 14764834852) (lf 3522847) (lf 3522847))) (node (node (lf 10805813397) (lf 8265069165716397735952) (lf 10805813397) (lf 10805813397)) (node (lf 8634058124478226456770) (lf 105012487356424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974505) (lf 747672310840082440) (lf 1974505) (lf 1974505)) (node (lf 3539279) (lf 9002839868166017318962) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 963882480913006620) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348761) (lf 81371108990996) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615723) (lf 127550597431308) (lf 8389615723) (lf 8389615723))) (node (node (lf 1187983) (lf 13690634275) (lf 1187983) (lf 1187983)) (node (lf 31339772796967) (lf 1008918478394753070) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 1098976173398417458) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 1098959680724369428) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054144109948558278664) (lf 1008923975214694486) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 1117005965339246656) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 127550328922200) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326251) (lf 801732000385220646) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 1080947480969150488) (lf 1319067) (lf 1319067)) (node (lf 13893165199) (lf 909832137216704520) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 828737102790721544) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 891813885987291192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 1116999920173121560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 131948911951912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510733373595) (lf 122608834625572) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 7748380189865518874644) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 927841589735833654) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 138546787123252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 122608834625604) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 127550328487972) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 702640709391581200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12027736550504854511682) (lf 1135043453861691456) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 134148204101727) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522875) (lf 8560199068592405823526) (lf 3522875) (lf 3522875))) (node (node (lf 2214830105) (lf 112160387104792) (lf 2214830105) (lf 2214830105)) (node (lf 6107619411) (lf 6375637004) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982863588) (lf 1044909887320686600) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3228009) (lf 101162318233656) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 1098979471933669432) (lf 90119)) (node (lf 4362346521) (lf 1080947480969347096) (lf 4362346521) (lf 4362346521)) (node (lf 133605361377491) (lf 101161445556236) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 1044909887589253128) (lf 2023543) (lf 2023543))) (node (node (lf 10268778631) (lf 89620667170844) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594819598) (lf 1080963973643681832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675210) (lf 14965997604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711438235534573676) (lf 9002758786880050085908) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 136353133035572) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693605) (lf 122609640030276) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 120958224842788) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 8855139796094808195088) (lf 3959660571) (lf 3959660571)) (node (lf 14430101703) (lf 1117005970976735310) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 828737101985054728) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 9002956955159259398182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3506553) (lf 127558113624132) (lf 1335435)) (node (lf 1368227) (lf 8855446045267516456984) (lf 1368227) (lf 1368227)) (node (lf 7852466197) (lf 7248535564) (lf 7852466197) (lf 7852466197)) (node (lf 16577650871) (lf 5905874956) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094371930122) (lf 13691805736) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 63225610002451) (lf 123158993305640) (lf 63225610002451) (lf 63225610002451)) (node (lf 9298167940976811278492) (lf 1004418176765280294) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1007727) (lf 7453313349478921994260) (lf 1007727) (lf 1007727))) (node (node (lf 83572884127876) (lf 123158389325888) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 8265123229802647207990) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 909835982755938374) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 134148203773988) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 981863889644290064) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 9150593980134220103758) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 891787497707962376) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162443) (lf 115454224400426) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 13691543619) (lf 134148204101720) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 918834390011133980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116164759) (lf 909808494965243924) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283625) (lf 101159633616908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706439) (lf 1008913530592428078) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 1135039055815114792) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450662432) (lf 14967078954) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023615) (lf 990907376675209236) (lf 2023615) (lf 2023615))) (node (node (lf 14429642899) (lf 119860458971226) (lf 14429642899) (lf 14429642899)) (node (lf 1532061) (lf 113263388508224) (lf 1532061) (lf 1532061)) (node (lf 108807751488355205487820840) (lf 115461539430482) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 801731996492840998) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 6420169582758764707864) (lf 270363) (lf 270363)) (node (lf 14832738507) (lf 860278797419986952) (lf 14832738507) (lf 14832738507)) (node (lf 7986896947) (lf 801715503818424328) (lf 7986896947) (lf 7986896947)) (node (lf 3473749) (lf 1098976173398458418) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355835527) (lf 783715955561054232) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 8265105201110486532124) (lf 57728185999397) (lf 57728185999397)) (node (lf 66526963769369) (lf 122606686879780) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 81368424153108) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 113262784528436) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 112162400288820) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 122607895085112) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 891803990382395428) (lf 17249018097) (lf 17249018097))) (node (node (lf 84122774184073) (lf 1080987066810892384) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865320480) (lf 1117010363385823296) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449960491) (lf 134148203937855) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 828753596807315494) (lf 3277107) (lf 3277107))) (node (node (lf 1269911) (lf 83567179104280) (lf 1269911) (lf 1269911)) (node (lf 1843407) (lf 120959097962504) (lf 1843407) (lf 1843407)) (node (lf 66528306159669) (lf 9002839845076273135624) (lf 66528306159669) (lf 66528306159669)) (node (lf 3490145) (lf 1044936275599589432) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 111056580591684) (lf 548883)) (node (lf 6510092321) (lf 963882480644571160) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 108858027065356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896983) (lf 747678904554258444) (lf 7986896983) (lf 7986896983))) (node (node (lf 1138699) (lf 112160655564828) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 1008908577555300392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 14966161444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 81369766379540) (lf 16980599029) (lf 16980599029))) (node (node (lf 3556941843) (lf 13690732579) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023607) (lf 1008923970718318644) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 14765514820) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 101159633616932) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 1008885487810969616) (lf 6107389979) (lf 6107389979)) (node (lf 1908935) (lf 1008926176989413466) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 666607514057605128) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 1044956070969933862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 134148204101700) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 85765396955164) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1531287650483863572) (lf 122605478903828) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 66528306077753) (lf 134148203511820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 123156241842216) (lf 1140973579) (lf 1140973579)) (node (lf 92487031319406406267060242) (lf 1008919572671741992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778331) (lf 1044940128051331110) (lf 778331) (lf 778331)) (node (lf 909407) (lf 8560117993903508357140) (lf 909407) (lf 909407))) (node (node (lf 1677910035) (lf 131954482479168) (lf 1677910035) (lf 1677910035)) (node (lf 16644513974) (lf 927843783054721082) (lf 16644513974) (lf 16644513974)) (node (lf 16577781959) (lf 122608834773062) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 120960372588580) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635348) (lf 1134986279256588304) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129207314784459) (lf 9150593984532266614870) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200723052) (lf 1044909887320260616) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293515) (lf 134148203937834) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1543577607) (lf 89619861766160) (lf 1543577607) (lf 1543577607)) (node (lf 819750800901554310) (lf 963856087936139292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1108007568553951382) (lf 1004418175557320724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284712) (lf 1098979471933243404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9346855575561) (lf 100066497314868) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 1008901980485484590) (lf 64324987297813) (lf 64324987297813)) (node (lf 1153045214564941984) (lf 97862910771250) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 1044916484390453268) (lf 8658067569) (lf 8658067569))) (node (node (lf 7896026202252887867526) (lf 131955086876784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16912957596) (lf 131955086458944) (lf 16912957596) (lf 16912957596)) (node (lf 136905372803303) (lf 1044957723190165586) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 1044926379994726438) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 8855139800492854706200) (lf 221207) (lf 221207)) (node (lf 12322920488879339946054) (lf 860288693024784392) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846332147) (lf 1044909887320309768) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 1044932977064869938) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 83567380529176) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440740) (lf 112161863352360) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12765570287405265141786) (lf 122607492284452) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980598971) (lf 1044916484390027284) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 123158389325876) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 13690732596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 1044940129259290680) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 120957419438116) (lf 3187075) (lf 3187075))) (node (node (lf 101715631349909) (lf 1117024659922944112) (lf 101715631349909) (lf 101715631349909)) (node (lf 680003) (lf 1117012562409111616) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 14764834911) (lf 16846250187) (lf 16846250187)) (node (lf 3473719) (lf 9002839861568947552294) (lf 3473719) (lf 3473719))) (node (node (lf 1237135) (lf 1080947480969248792) (lf 1237135) (lf 1237135)) (node (lf 1974477) (lf 1098983321566609416) (lf 1974477) (lf 1974477)) (node (lf 68727597867061) (lf 74774039003144) (lf 68727597867061) (lf 68727597867061)) (node (lf 3195235) (lf 909828285704781880) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 120960372588612) (lf 1204357)) (node (lf 10805780625) (lf 1117004867975446552) (lf 10805780625) (lf 10805780625)) (node (lf 5973368901) (lf 122609640030220) (lf 5973368901) (lf 5973368901)) (node (lf 16712130803) (lf 81369766199308) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 13086654504) (lf 2885902347) (lf 2885902347)) (node (lf 16107552912) (lf 117653516058664) (lf 16107552912) (lf 16107552912)) (node (lf 121510733389981) (lf 105014500868134) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050845) (lf 801722102096216084) (lf 17249050845) (lf 17249050845))) (node (node (lf 3556974613) (lf 113254932676643) (lf 3556974613) (lf 3556974613)) (node (lf 35737953542185) (lf 112162400370742) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274535) (lf 127550328922180) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1044936275599491108) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 112159850135568) (lf 14698127515) (lf 14698127515)) (node (lf 15570878600) (lf 1135030265090900064) (lf 15570878600) (lf 15570878600)) (node (lf 16175194287) (lf 666607517547266056) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 1098969576329019430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 120960372637778) (lf 2483101701)) (node (lf 1368103) (lf 1008892084880736284) (lf 1368103) (lf 1368103)) (node (lf 65426915254343) (lf 1004400583371014164) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 1044926379994693644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723147) (lf 95668450787374) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 1117010363385823272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827035) (lf 1098983323579875366) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 945837291111743508) (lf 2105583) (lf 2105583))) (node (node (lf 5838659603) (lf 138546787123235) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 1080966172667019322) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908841) (lf 122608834936902) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 7248478244) (lf 3359007) (lf 3359007))) (node (node (lf 10537361557) (lf 1080976070419546128) (lf 10537361557) (lf 10537361557)) (node (lf 120410416439435) (lf 9298240000213807661152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 6567788562548890320904) (lf 16175194345) (lf 16175194345)) (node (lf 3440975) (lf 990893085037101106) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617434119) (lf 79169334018064) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1116978477548437532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8120901719) (lf 122610311659540) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410180968632) (lf 127550328700940) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1224996691971784712) (lf 4295393315) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11363716796102272647188) (lf 1116988373153087534) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 942183) (lf 122607492595762) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1098999265290518548) (lf 8658034785) (lf 8658034785))) (node (node (lf 48932092846101) (lf 1008919577168183374) (lf 48932092846101) (lf 48932092846101)) (node (lf 516151) (lf 981897974504865856) (lf 516151) (lf 516151)) (node (lf 16175145189) (lf 1099000918718709842) (lf 16175145189) (lf 16175145189)) (node (lf 3244331) (lf 801731999043043366) (lf 3244331) (lf 3244331))) (node (node (lf 778263) (lf 112160386908184) (lf 778263) (lf 778263)) (node (lf 16040714443) (lf 122604673859592) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 801715506368626696) (lf 16577880243) (lf 16577880243)) (node (lf 3391835) (lf 1044932977333436466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13745036271621) (lf 963877532842246168) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994520702000933650442) (lf 13690634280) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 138003542139091) (lf 6375899172) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 6567788569145960087572) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 123151745286196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 1099000916973879352) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 97859890659364) (lf 3260675) (lf 3260675))) (node (node (lf 720660063086346376) (lf 684626312492679184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1459221259480481796) (lf 1135030259721961536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639371844329750628) (lf 1099005865245966440) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 1044926379994939430) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 9150404799263056248856) (lf 1826959) (lf 1826959)) (node (lf 1974417) (lf 81370235961356) (lf 1974417) (lf 1974417)) (node (lf 139104933028083) (lf 909801898767892488) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 9002956965054864048184) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 14764671044) (lf 1204359)) (node (lf 303139) (lf 8855401009271242670104) (lf 303139) (lf 303139)) (node (lf 5570600981) (lf 14765514764) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 2818867212) (lf 16577880279) (lf 16577880279))) (node (node (lf 111061010333835) (lf 4496818216) (lf 111061010333835) (lf 111061010333835)) (node (lf 32439150206995) (lf 136347495432232) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103322218653) (lf 105014501081126) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 801722104780570644) (lf 1056887) (lf 1056887))) (node (node (lf 86321931657349) (lf 117658683621440) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279119913) (lf 1116992771199598646) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986798631) (lf 14966161476) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 5906137124) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 837748699823554576) (lf 14698111115) (lf 14698111115)) (node (lf 58829174300683) (lf 8043744299713359953998) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 74769609555976) (lf 16040911023) (lf 16040911023)) (node (lf 3227975) (lf 101159633616938) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 1098993765584830546) (lf 4630618117)) (node (lf 30239724199943) (lf 112160655441948) (lf 30239724199943) (lf 30239724199943)) (node (lf 103367511432038939215151126) (lf 81370236354580) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 97861098684428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 112163273687086) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 1080987063388209192) (lf 31339638579221) (lf 31339638579221)) (node (lf 1585337444088922200) (lf 6375899178) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2056431) (lf 81371108769812) (lf 2056431) (lf 2056431))) (node (node (lf 10268893319) (lf 113263388508227) (lf 10268893319) (lf 10268893319)) (node (lf 12550824091) (lf 1008918479200059450) (lf 12550824091) (lf 12550824091)) (node (lf 62129454227497) (lf 111057050468426) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 134155183489060) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 8265105194513416765456) (lf 121506840682645) (lf 121506840682645)) (node (lf 8043708269824413548682) (lf 74773166129160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105585) (lf 990883186613731336) (lf 2105585) (lf 2105585)) (node (lf 3162451) (lf 891810587452407858) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 963859940119330832) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 1008918477186793500) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526426882073) (lf 122605479493652) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 747678904554389524) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187977) (lf 13691543604) (lf 1187977) (lf 1187977)) (node (lf 65424633258023) (lf 8265069182209072152622) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 1098976173398679602) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 91262283989028) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054252200188107210772) (lf 1008923977362178134) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 1135020364117164096) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 127558314950744) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 9002812839971183280166) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 1116976278524985368) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 945860934235734024) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 7748461248061741924360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375457) (lf 909828284765208632) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061023700435124228) (lf 783715955829489692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 138546787024936) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 111063492804644) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 747678907909849108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 963877534855512118) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 113263388508212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 111057050353732) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 134148203560996) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635262088) (lf 702640710196887568) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12027664488512300269574) (lf 963883583645859918) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 134155384815724) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 9002920926362240368678) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 927825091357048856) (lf 2214830097) (lf 2214830097)) (node (lf 7718264915) (lf 105014500835340) (lf 7718264915) (lf 7718264915)) (node (lf 138555110105330) (lf 74774039166984) (lf 138555110105330) (lf 138555110105330)) (node (lf 3309929) (lf 1098979471933505592) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 909835981346619460) (lf 155655)) (node (lf 6509830169) (lf 1116976278525181976) (lf 6509830169) (lf 6509830169)) (node (lf 133605092909203) (lf 12818350092) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 9003056017858387312648) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268778629) (lf 85766403784732) (lf 10268778629) (lf 10268778629)) (node (lf 11745419407) (lf 1116992771199516712) (lf 11745419407) (lf 11745419407)) (node (lf 8191345281055680184474) (lf 14967078948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711436586065756268) (lf 801722100888190996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677893651) (lf 1116992774085738550) (lf 1677893651) (lf 1677893651)) (node (lf 66524279136309) (lf 138552156323892) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 12818513988) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044932977064558628) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 79169132494864) (lf 6107144219) (lf 6107144219)) (node (lf 15503909063) (lf 1135020369486250062) (lf 15503909063) (lf 15503909063)) (node (lf 7449960527) (lf 74771354189832) (lf 7449960527) (lf 7449960527)) (node (lf 3506497) (lf 1044926379995103270) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3539321) (lf 134155183489092) (lf 1597579)) (node (lf 1466531) (lf 9150593950447406153752) (lf 1466531) (lf 1466531)) (node (lf 7852302357) (lf 134153237331980) (lf 7852302357) (lf 7852302357)) (node (lf 9150697582724241866934) (lf 14764245004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1206980094170578948) (lf 113262784528424) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 63225878437907) (lf 131955086458920) (lf 63225878437907) (lf 63225878437907)) (node (lf 1135028616763637916) (lf 105014501244966) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007711) (lf 7748461254658811691028) (lf 1007711) (lf 1007711))) (node (node (lf 85771907383428) (lf 131948912050211) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 8855446061760190873654) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257831) (lf 945864779774967878) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 120959567183908) (lf 3473689) (lf 3473689))) (node (node (lf 18143888187405) (lf 1008885487811166224) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 9298167932724164952142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 909801896485879816) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 5906137130) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9933226117) (lf 878285499884830736) (lf 1099005860212736104) (lf 9933226117)) (node (lf 88859811120685952352403462) (lf 837755296893321244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 135804116066455) (lf 1004413777510744084) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 101160975794188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 1080959579020197934) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 1135043453861691432) (lf 31339638464533) (lf 31339638464533)) (node (lf 17248821469) (lf 127556167467050) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 8560235087493820203028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159239) (lf 123158993305635) (lf 12282159239) (lf 12282159239)) (node (lf 2072763) (lf 117661435084864) (lf 2072763) (lf 2072763)) (node (lf 13282160193960349040680) (lf 115455096979538) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 828753594659717158) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 702645109048705048) (lf 270359) (lf 270359)) (node (lf 14765629642) (lf 1004393985495842824) (lf 14765629642) (lf 14765629642)) (node (lf 8255332403) (lf 828737101985300488) (lf 8255332403) (lf 8255332403)) (node (lf 3539285) (lf 990900781618610226) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 89620398637080) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 8855446047466539712540) (lf 57727112224777) (lf 57727112224777)) (node (lf 12691900407449987498008) (lf 12818137124) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980599027) (lf 945837291111481364) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 117658683621428) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 1008906378532012084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 909818389160312868) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462613) (lf 1080987068958376032) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 1135024762163740736) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 134153237332056) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 990893084231794726) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 112160387006488) (lf 1269903) (lf 1269903)) (node (lf 1974479) (lf 1044940126038065160) (lf 1974479) (lf 1974479)) (node (lf 8389566579) (lf 909801896486141960) (lf 8389566579) (lf 8389566579)) (node (lf 3514795) (lf 101162318069816) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 1044946171204288580) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 981896879154085912) (lf 10805813401) (lf 10805813401)) (node (lf 1089988771729391762) (lf 122608834625548) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 801722100888010764) (lf 7986896951) (lf 7986896951))) (node (node (lf 1812045835) (lf 112163273539612) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 1080966172666970152) (lf 1433745) (lf 1433745)) (node (lf 139103322218715) (lf 134153237332004) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 1044916484390076436) (lf 16980599005) (lf 16980599005))) (node (node (lf 29139004497941) (lf 13691543616) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 1080987063388209204) (lf 31339772715033) (lf 31339772715033)) (node (lf 16376463589) (lf 14764728388) (lf 16376463589) (lf 16376463589)) (node (lf 3244301) (lf 945857082320945188) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 1080943082922639376) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 1080983771027472474) (lf 1630345) (lf 1630345)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 1098999266498478118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1098999268645961798) (lf 1089541)) (node (lf 10773348921001831055364) (lf 85766202261532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1531287650886516756) (lf 860278798225293332) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 66528305946681) (lf 801731996492808204) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973575) (lf 123151745310760) (lf 1140973575) (lf 1140973575)) (node (lf 133603213631667) (lf 1080977167783411752) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 1044957720237375526) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 828743702544842772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 136347495432227) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475160) (lf 963872580610555962) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577781927) (lf 120959567388742) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 1098993765584617508) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 927853683088670736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 120410282221707) (lf 9298167937122211463254) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723048) (lf 74774038741000) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342667) (lf 127550597431338) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652258) (lf 981870486714056732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553853078) (lf 81370236518420) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 115454224400396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143082815497) (lf 100060054863924) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363446580124630417428) (lf 112161863499822) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 843877) (lf 122607492431922) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 81371108933652) (lf 8658067553) (lf 8658067553))) (node (node (lf 1253401) (lf 131955087138928) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 136353133035584) (lf 1564735) (lf 1564735)) (node (lf 16175145191) (lf 115455969452114) (lf 16175145191) (lf 16175145191)) (node (lf 3424553) (lf 1098969576328478758) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 83566373699608) (lf 221199) (lf 221199)) (node (lf 12322920488879339945998) (lf 1004403881100640264) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 74774038790152) (lf 16443662547) (lf 16443662547)) (node (lf 3178841) (lf 1098976173398622258) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13745036271623) (lf 112161126023192) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 1008901980485435432) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12765696389844703002650) (lf 105015708942372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315739) (lf 81371108507668) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 131952334995508) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 113254932676660) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925315) (lf 122607895412792) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1044926379994693668) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 1135043458626453624) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1135026961187029056) (lf 1630403) (lf 1630403)) (node (lf 137454927306954) (lf 134155183489119) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506487) (lf 945847186716393510) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 1116976278525083672) (lf 1564823) (lf 1564823)) (node (lf 1679505) (lf 1098953083654496264) (lf 1679505) (lf 1679505)) (node (lf 8121131109) (lf 1098953083654275080) (lf 8121131109) (lf 8121131109)) (node (lf 3228003) (lf 945857082723811384) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1044950569250865220) (lf 1335429)) (node (lf 15100813465) (lf 1135019266484961304) (lf 15100813465) (lf 15100813465)) (node (lf 7852466259) (lf 12818513932) (lf 7852466259) (lf 7852466259)) (node (lf 16712130791) (lf 1044916484389896204) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 107214597963816) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 119852807749672) (lf 1466419) (lf 1466419)) (node (lf 139103053766813) (lf 860285396503117862) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 7748434233061047418900) (lf 16980549853) (lf 16980549853))) (node (node (lf 3557007381) (lf 113260637044800) (lf 3557007381) (lf 3557007381)) (node (lf 35737953542169) (lf 981884780365217846) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449927751) (lf 127558314950724) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 101162317971492) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 963849490866274320) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 1117024662674407536) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 990873291008933896) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 828760191729549354) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 115455969394770) (lf 4630585349)) (node (lf 30239724216359) (lf 1080949679992406044) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426781003847) (lf 828743699524943892) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1098969576328445964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 819750800632234030) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376418857106) (lf 1135024762163740712) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827031) (lf 1098969576328912934) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 81369766592532) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 138546787147840) (lf 5838921751) (lf 5838921751)) (node (lf 11584834533905444192282) (lf 1116994970222854202) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642343) (lf 1098987168514957382) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 134148203937828) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230805) (lf 1117004867438575632) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509461643) (lf 12818571300) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974511) (lf 6789149491433807593480) (lf 1974511) (lf 1974511)) (node (lf 3457359) (lf 8560118010396182773810) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764917767) (lf 107212047908880) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 1134992876326354972) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973401625) (lf 1044940126843371540) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 134148203937804) (lf 2056315) (lf 2056315))) (node (node (lf 1224996691971768328) (lf 10939269172) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11363716797751741415444) (lf 1135002771931004974) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 942115) (lf 1044940128856637490) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 1044916484659019796) (lf 8658034753) (lf 8658034753))) (node (node (lf 48932092846089) (lf 1008919579315667022) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 1008919572671742016) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 14764728408) (lf 16712016101) (lf 16712016101)) (node (lf 3260715) (lf 990889785696862246) (lf 3260715) (lf 3260715))) (node (node (lf 778255) (lf 963853888912687128) (lf 778255) (lf 778255)) (node (lf 13893197967) (lf 891817738707189768) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 990889783683596296) (lf 16846315731) (lf 16846315731)) (node (lf 3490139) (lf 9003056040948131495986) (lf 3490139) (lf 3490139)))) (node (node (node (lf 22541129293829) (lf 1008895936929988632) (lf 22541129293829) (lf 22541129293829)) (node (lf 10994736881380318601250) (lf 117653515960360) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510733439131) (lf 14965833764) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 6789149498030877360148) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 100066497396790) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 131948912050228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 108864469516356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 101158828195876) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635278484) (lf 918817896531165200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1630279) (lf 1117024657037197376) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 1099005860212703327) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 91266713419814) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627507527822) (lf 837753097870065688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1080987069697327248) (lf 122605478772748) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 139104933028069) (lf 990907375869902856) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178857) (lf 120958627807288) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 127550328864836) (lf 1335431)) (node (lf 319523) (lf 9150548914451132366872) (lf 319523) (lf 319523)) (node (lf 7852417045) (lf 14764728332) (lf 7852417045) (lf 7852417045)) (node (lf 16577880247) (lf 97859890610188) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559947) (lf 13690535971) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878454323) (lf 138546787123240) (lf 63225878454323) (lf 63225878454323)) (node (lf 1135030266232520908) (lf 91265841004582) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056879) (lf 9002812830075578630164) (lf 1056879) (lf 1056879))) (node (node (lf 702645114753925252) (lf 123151745286179) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279119897) (lf 1008918478931623990) (lf 66524279119897) (lf 66524279119897)) (node (lf 6912794663) (lf 134153237332036) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 14764507172) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 112159850233872) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519692063694914) (lf 8265105228598277226574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 801715503818375176) (lf 16040714415) (lf 16040714415)) (node (lf 3260743) (lf 101160975794218) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 134155183489112) (lf 2483200005)) (node (lf 56628540203047) (lf 1008892084880834588) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215052822) (lf 122605479165972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 120958224842764) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 927848737299611694) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 1117015860944044072) (lf 64325255864371) (lf 64325255864371)) (node (lf 1585320401457315872) (lf 14965833770) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2056383) (lf 1098959680724041748) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 113263389466702) (lf 12282175639) (lf 12282175639)) (node (lf 16845856947) (lf 1080976073238118458) (lf 16845856947) (lf 16845856947)) (node (lf 66527500738601) (lf 111057922941002) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195173) (lf 127550597431332) (lf 3195173) (lf 3195173))) (node (node (lf 14832378013) (lf 9150548910053085855760) (lf 14832378013) (lf 14832378013)) (node (lf 8634004080183119200394) (lf 1004384089891045384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 8560036922513145774088) (lf 1990771) (lf 1990771)) (node (lf 3375445) (lf 97862441009202) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 1080976071224852508) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120967257) (lf 1098983322371915796) (lf 8120967257) (lf 8120967257)) (node (lf 8389615675) (lf 81366679322644) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319057) (lf 13690757172) (lf 1319057) (lf 1319057)) (node (lf 93694038668630720082395158) (lf 9150512897748741242926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 801731996492808228) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252196339615170568) (lf 1117010368419266646) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1441187619047669792) (lf 981902372551442496) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8255283307) (lf 12818677848) (lf 8255283307) (lf 8255283307)) (node (lf 3408175) (lf 828753595465138214) (lf 3408175) (lf 3408175))) (node (node (lf 1319055) (lf 1134990677302902808) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 1004418174752014344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 828737104132898824) (lf 2007157) (lf 2007157)) (node (lf 3408225) (lf 945857082321043512) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098481635332) (lf 89620667072540) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 25841409253391) (lf 100059853537320) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410684874907) (lf 122609640030244) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619436) (lf 990883187419037716) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 981884785264377910) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 117661435084852) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 122609103093828) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 828760191729549348) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 702640711002193936) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 981897982155374670) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 666607512983797768) (lf 7584211051) (lf 7584211051)) (node (lf 3375425) (lf 945847187119161382) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 963853888912883736) (lf 4362346525) (lf 4362346525)) (node (lf 6107586579) (lf 122606686879756) (lf 6107586579) (lf 6107586579)) (node (lf 136355885498596) (lf 1098953083654438920) (lf 136355885498596) (lf 136355885498596)) (node (lf 3342697) (lf 1044956072177893432) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 945864778902454340) (lf 548871)) (node (lf 4362346513) (lf 1134990677303099416) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 6375899148) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 1098953083654602760) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268844169) (lf 112160655302684) (lf 10268844169) (lf 10268844169)) (node (lf 16040452263) (lf 102258876825640) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675162) (lf 127556167467044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534524524) (lf 828743699055067156) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 29139004465171) (lf 1135007172595253302) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558569) (lf 1008919572671742004) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564517) (lf 6376063044) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 97863783039012) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 112159850037264) (lf 3959644179) (lf 3959644179)) (node (lf 14430036103) (lf 1008923977966157910) (lf 14430036103) (lf 14430036103)) (node (lf 7449960495) (lf 1044909887320064008) (lf 7449960495) (lf 7449960495)) (node (lf 3522881) (lf 91266713583654) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3187075) (lf 127550597431364) (lf 1335443)) (node (lf 29139809902597) (lf 9298167903037351002136) (lf 29139809902597) (lf 29139809902597)) (node (lf 1531287650886631492) (lf 134148203995148) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2039929) (lf 127550328438796) (lf 2039929) (lf 2039929))) (node (node (lf 1206980094371930116) (lf 117660831105064) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 92487031319406406334308386) (lf 136353133035560) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1135030266232406172) (lf 122606687289382) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 974959) (lf 828743701202665492) (lf 974959) (lf 974959))) (node (node (lf 85772108734596) (lf 131952334995520) (lf 85772108734596) (lf 85772108734596)) (node (lf 136901614297241) (lf 9150593966940080570422) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 1044946171204288548) (lf 3490073) (lf 3490073))) (node (node (lf 10477894764999764770828) (lf 1080943082922835984) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 120410416455883) (lf 8265123247394833252438) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 74772696563720) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244363) (lf 14764671018) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 89619861667856) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 112160655540252) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108007568553951430) (lf 945860935041040404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641238713) (lf 120958627545100) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864357) (lf 819750793317351470) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101304993) (lf 1004403883919212594) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 123158993854560) (lf 14429642887) (lf 14429642887)) (node (lf 16980074653) (lf 119860458373184) (lf 16980074653) (lf 16980074653)) (node (lf 13282196222757368004648) (lf 122609640079442) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211559) (lf 91264028852262) (lf 3211559) (lf 3211559))) (node (node (lf 270351) (lf 918820096091324440) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 105012487602184) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 74771354435592) (lf 7718199347) (lf 7718199347)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 83567178965016) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 9298167905236374257692) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794139) (lf 14965620772) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 81369766330388) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422740499) (lf 117660831105076) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 1116992771199516724) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 105015709204536) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281824) (lf 945847186716147748) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 101715094462601) (lf 1117015863829921888) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 1008926169741606976) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 134155384815704) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 963853888912785432) (lf 1564827) (lf 1564827)) (node (lf 1695889) (lf 105012488142856) (lf 1695889) (lf 1695889)) (node (lf 68727329415221) (lf 74772696825864) (lf 68727329415221) (lf 68727329415221)) (node (lf 3539297) (lf 1098979471933341752) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 111057922768964) (lf 1106053)) (node (lf 10805813393) (lf 1008918476918358040) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970752647314) (lf 111057050353676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 828743699054886924) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 13690732584) (lf 1974447) (lf 1974447)) (node (lf 123709890977949) (lf 134148203995172) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 1098959680723828756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946361877) (lf 13690757184) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136297) (lf 1117015860944044084) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 14967078980) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 101160975794212) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 1134986279256391696) (lf 10537361547) (lf 10537361547)) (node (lf 15637995657) (lf 1080987069562355808) (lf 15637995657) (lf 15637995657)) (node (lf 16175194343) (lf 6789068426640514777096) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 1044926380263669798) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3416479) (lf 1098989367538155594) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 112160655343644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1761367) (lf 1004393986301149204) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 828753594659684364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 123158389325864) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 1008923970718318632) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778319) (lf 105014501408806) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 9002839851673342902292) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 136350381572160) (lf 3691192343) (lf 3691192343)) (node (lf 16644513944) (lf 981886979388473402) (lf 16644513944) (lf 16644513944)) (node (lf 15503777959) (lf 122610312069190) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 14764671012) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 963882480107700240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129206375243915) (lf 9150593986731289870426) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200706664) (lf 1098953083654012936) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 828760192534904882) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 79169132453904) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1008892084880932892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798001593970114710) (lf 122605479329812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 5906137100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1224988445433233416) (lf 107214597963828) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11363716797751741530148) (lf 981880382318706734) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 1098959680724205588) (lf 8658067521) (lf 8658067521))) (node (node (lf 48929945346057) (lf 136353133387896) (lf 48929945346057) (lf 48929945346057)) (node (lf 532543) (lf 138552156323904) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 122609640243282) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 6789203551122010554406) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 819738698689347608) (lf 778267) (lf 778267)) (node (lf 12322920488879339913230) (lf 105012487815176) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 801715505026449416) (lf 16443662515) (lf 16443662515)) (node (lf 3277145) (lf 1044956071775240242) (lf 3277145) (lf 3277145)))) (node (node (node (lf 22541129293831) (lf 112163273506840) (lf 22541129293831) (lf 22541129293831)) (node (lf 32438747488267) (lf 100059182432296) (lf 32438747488267) (lf 32438747488267)) (node (lf 12765696389844702937114) (lf 122607894986788) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846315707) (lf 1098959680723779604) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 138549404860468) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 117653516058676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925283) (lf 1098979471933300792) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 91266713174052) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 5756068777307456864272) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 1080987063388209216) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 134155385667700) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 91265371242534) (lf 3522871) (lf 3522871))) (node (node (lf 1826967) (lf 819738699360550936) (lf 1826967) (lf 1826967)) (node (lf 1974497) (lf 1099000913752653832) (lf 1974497) (lf 1974497)) (node (lf 8121131061) (lf 9002902895471056437256) (lf 8121131061) (lf 8121131061)) (node (lf 3260771) (lf 990907379091128376) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 115455969345604) (lf 1597573)) (node (lf 1008894837687255184) (lf 8265069170114444247064) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973368853) (lf 6376062988) (lf 5973368853) (lf 5973368853)) (node (lf 16712130775) (lf 1098959680723648524) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 4295295011) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 123151745286184) (lf 32439284441139) (lf 32439284441139)) (node (lf 139103322218701) (lf 860288695038050342) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 801722103438393364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3556941829) (lf 113254932701248) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023605) (lf 1008906378532094006) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449927719) (lf 12818677828) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 1098979471933243428) (lf 3440913) (lf 3440913))) (node (node (lf 14698111123) (lf 1008885487811067920) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 1135039061183922288) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 9002677715489687502856) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 1044932977064558634) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1098993765584666706) (lf 1409392645)) (node (lf 25841275035655) (lf 783712100559470620) (lf 25841275035655) (lf 25841275035655)) (node (lf 103367511432038939215151174) (lf 1004403881905946644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643491687329514818043960) (lf 5905924108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956875) (lf 837765199141748782) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1008926169741606952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 1099000915765919782) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 120956211724308) (lf 2105535) (lf 2105535))) (node (node (lf 84023517546404981246148614) (lf 113263388508195) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104751532957909018) (lf 927853685907243066) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62129454243881) (lf 1099000917913403462) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 127558113624100) (lf 3490079) (lf 3490079))) (node (node (lf 14832345243) (lf 1135019265948090384) (lf 14832345243) (lf 14832345243)) (node (lf 129207314768011) (lf 12818571352) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 747672309497905160) (lf 17248952553) (lf 17248952553)) (node (lf 3490127) (lf 828760195219259442) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 112161125957648) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 927853683893977116) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769431) (lf 1044957719029415956) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615731) (lf 134155183489036) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956873) (lf 4496818228) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 963882482120966190) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 122607492759602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 9003056024455457079316) (lf 8657969249) (lf 8657969249))) (node (node (lf 84626873552489231146975240) (lf 1117005968225271886) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 1080977167783411776) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 14967079000) (lf 16712081641) (lf 16712081641)) (node (lf 3309867) (lf 8560090982201348735014) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 1008889885857480728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16040714439) (lf 1004411577682149384) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699)) (node (lf 3539291) (lf 1098976173398786098) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 1008913529116033048) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 123151745187880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139083) (lf 108864469516324) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 747678906567671828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 112162401181750) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 136347495432244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 108858027065412) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 5905924132) (lf 3293443) (lf 3293443))) (node (node (lf 828746454143238280) (lf 8264825971336519286800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 47834057990151) (lf 1135039055815114816) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 1099005867393450088) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506491) (lf 1098969576328691750) (lf 3506491) (lf 3506491))) (node (node (lf 1318945) (lf 918836588765986840) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 12818087948) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 120955406581768) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3211625) (lf 1044936275599753272) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 7248478276) (lf 1597575)) (node (lf 352291) (lf 9298122867041077215256) (lf 352291) (lf 352291)) (node (lf 7852466245) (lf 127556167467020) (lf 7852466245) (lf 7852466245)) (node (lf 16577781975) (lf 101158828146700) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559941) (lf 13691543592) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439284424723) (lf 113263388508200) (lf 32439284424723) (lf 32439284424723)) (node (lf 1008927827197264028) (lf 122606687125542) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056863) (lf 828743699860488212) (lf 1056863) (lf 1056863))) (node (node (lf 702645114753925252) (lf 123156241842240) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953443865) (lf 1117004869988712502) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040927463) (lf 134148203995204) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 127550328700964) (lf 3277079) (lf 3277079))) (node (node (lf 8043618171440365453450) (lf 927820693310537744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175256455500754599946) (lf 8265123242996786741326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 828737101985251336) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 1044936275599491114) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 127550597431384) (lf 4630683653)) (node (lf 56628003266567) (lf 1080949679992504348) (lf 56628003266567) (lf 56628003266567)) (node (lf 135804116164807) (lf 891794096455729172) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1044932977064558604) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 963865988708352046) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 1135030259721961512) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450662432) (lf 108864469516330) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 909808494495481876) (lf 2023663) (lf 2023663))) (node (node (lf 14429659287) (lf 117661435715670) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 8265069188806141919290) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642281) (lf 1098989367538212938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 1099005860212703268) (lf 3227941) (lf 3227941))) (node (node (lf 14832345237) (lf 9150593946049359642640) (lf 14832345237) (lf 14832345237)) (node (lf 8634058123378647646346) (lf 105012487553032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 747672312182259720) (lf 7852679251) (lf 7852679251)) (node (lf 3391829) (lf 1044932977064706098) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 1117004868243882012) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288921) (lf 1099000914557960212) (lf 6510288921) (lf 6510288921)) (node (lf 8255332443) (lf 801722100888141844) (lf 8255332443) (lf 8255332443))) (node (node (lf 1204243) (lf 13691805748) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 837769590141796404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 105015709040696) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 828753594659684388) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054252200188107210760) (lf 1008926176385433690) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441222253865320504) (lf 1008923970718318656) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315742795) (lf 7248535640) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 7305739406784581795878) (lf 3506479) (lf 3506479))) (node (node (lf 1564833) (lf 783709901536215064) (lf 1564833) (lf 1564833)) (node (lf 1695949) (lf 74773166751752) (lf 1695949) (lf 1695949)) (node (lf 68727597867123) (lf 8560117987306438590472) (lf 68727597867123) (lf 68727597867123)) (node (lf 3440993) (lf 101160975892536) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061028098951421956) (lf 819744752848519196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142112669538808283150) (lf 112162400288808) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003407855771) (lf 12818513956) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 8560036929110215540756) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 1008906383028650038) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 123158993305652) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852630117) (lf 115461539381316) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 97861098684452) (lf 3178761) (lf 3178761))) (node (node (lf 1946378259) (lf 918820095554453520) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 1008919579919646798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 74769206706184) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 990907377883168806) (lf 3408193) (lf 3408193))) (node (node (lf 6509830173) (lf 981868287690801176) (lf 6509830173) (lf 6509830173)) (node (lf 63227757748243) (lf 105015306240012) (lf 63227757748243) (lf 63227757748243)) (node (lf 138554908754148) (lf 1044956068956667912) (lf 138554908754148) (lf 138554908754148)) (node (lf 3178861) (lf 1098999267706437688) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p30941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103a223c4b5088d112625a8448899712c4265448b8966122a243c4b3090d12162598484891312cc244517986da45e2808c327202144ce1b89132a10b12d484250b5844a42d2847c359211d15e61118578a31706fc09051898fbe1c8e40f8722a30f414c12885250725461620f8f0a849f14bc12747358e6a075a8b9d1731d063e242108f76a307142c2ac918189ca17e23a6c81f0e991f2e3f287ca8ed3207c3b4517f80c245dc866517d842a05e28bdc19b024d19ae02e866aa2f301a42978388a2ef030405e802aa2eb139c00f90cca0230d6430c813d05ed12fe25486db097d3b0676084150846107c7594ec19d82107420c8eb49d833b042129010881b0dc42065173a2e63dbc2128e7aa2e7108c20f8e76a2e304fc8a5516f83fa45b60c181aaa2d7107480951698da611748ab916783fe1f9c0d587318f121cc28b2c20b2285458e0c5866307f211b28b0c45d08a62d7a261c4a90985457e22e8453155d2866230845d08a628622c6c58f0b1a13d28aec359027a0bca8adc1ff09521b4c881863122b31f7c40ec81f1039455e25481ff097d45568aa915713a20c2c4e7515786460c4453e5155864a0c3c19089eea2a714942ac515180ba010c04450199d7a408420b9018a29f3b4c812841b2071453635886b90d2d10362ec840ca29712d430f83850899452662f8d53083634828a3c21502e9103607f840ca28b0e4c1e88388a28712a436d84bf217a0d8a235c18507f211aa8a0c4b1042a1b84265513f842a132a89ec561011e135c13b87f30eb31dec3ac513b81ea103a89cc043023e44de00d8088a26b01741285133896612d420451318a5a14a436242a984420aa2897c37101ea103285cc6df217144b61b8840ca2571444027854700fa44a63fd87058fb21c12893c21302f14496437831f122141de111852504991d6e83b875a8dfb02bc14142db8a36170c16d84d704861bf43f951238d9217ac340512193e6446a88fc4fb0a8d44762cd859709e9446e10f808f04f141461c983d707112b9e828839293e741cc38449ed93e627b488d8ae106462b9a88dc30906222bda4f6c9f313da278418589e2a2331ae43578650a22f1b2c3405115827e112a889c3570b96173c1a0511183b2078c0b9510f843e025413c47938fb21e4a886c1d903c605e2885c5b70b661b12884c225027603dc12884e50565441e34a85faa0a714bc8295105822a06aa881c45d097d44062c18355015e0a02405c82d105e202a87fc6cf06c143f625486d7098143ee2818561043e023c84c827721f341cc39d50f7a1a21b7436250f586da12dc25a8388a1e7190432486c4a1e3025413b4761904e1d82877d0ef04c2096c77050ef9eba095c785417b82f6141c281902a82f73c8427f8f2282ef05dc0ed817aa1db03fc20842df86a60b7a875c7010f19411e1a79046a1d300d41b950e786da018c0628388849f088c0348287049d43961719052a1c7064c0c783baa1c31df486fc8390eb5437625484c10352436e3ee90d9905e1caa86bc13f02f143562d690d3a0ee1eba868c6670cca13d2867c5690b3d4336111824ea0a7088c82950cb8ad60ef41dc80230cda13d2864c50b0c8e1562863c1cd01a143160c2846ea187160c2d650c18b0608d414150bf8952082c82384c1217b1e143f1c7e50fc542ee331818b066d42e62c686c4a16f12cc1ab86750d8942d62ec80ff0565426e26b909b0aed42ce18f830d162542c627e822ea15f147402b837ea15b095c11690ab80f620a639e870190521c02854c533072519ae03483928ca719ac362464f8ca61ac432750a7954a0fbc55150a58dbe1a5a851c8010e7d4286132822ca13f1bac3c5509d89ae426e3ff88270fd1426610d80390461425e2af8572a12b15842b95093841a05d2848c3730aee42363c78801902e20023a7d08d0e9d423e311814905ed1e8e3d1908d904e1e2a845c16902c607d2844c5d70cea0ad2843c507059608c2842c6230292112a841c1ff03ae12fc39988390fb542063d188270e1141fe31e86430d89208e39387e51045049e33484868243049c00981208af31494174806504a115d62bc84cf0ae941f683e816b023941f607781f502ca047283ac4f50b3e172c36240ef81e203bc0fa47458a8e41d43a2507b896e16741ee504f844a413a3a5c3df14611bf637e874a8f3f1f643cf5063a0c61d3a83cc6ad0b5a20dc83bc83910111e5e41387a28dd71bac3cb5075904e1fd2839c8270e9d41c60108124a0df1e643d247f7827e07d23b1c51106f91bbe37787f68deb1bd43b147998dde1e62836c6f90ead41ae01a803320d300bc71050678aee41963d19063904e1ffa3d5c6cb0b591d4607981248df31be43d547478e8e20a43a85061904e1d123a9c8170ea5417e06a905d8fc21c664088718a0b7050c0a3802aa0b305140a0802aa0af04ec09c802aa0ab02bc069505380d209421b1c34f06c5180607982b28bf7180426e85fa950b414c18b82ff06262a12829d05316360c0454d5053860a0c6c53e49f393e6414c18e830513dd414e4f98b1b060628124f9c31705fe0c544f94a1d88be11742288a1ca0a30f7c1c4504f81e6173c159504d94262e4422c8b88a097083409e8178845b086c116504988263b0a6bed0491afa00bc0198e089afb41246c580391af941260188037007a35fa823c20b06c1) (ReplayFast.packedGroup 6 0x492603b80d2a48f1cbc3c2524581620342921c5a10525490637a86f2a47f06340c7802aa47b1734897523b83ea0bb4145523980ee04c40af920d01a548de1ba853300d60e4a91ac375079d48ce2bb92318e222012917d21b231d48b630d86c4a457162c1e645d38ba61b12914c58b0501489e2a392258dde1cf2911c6f90e654886374873b0461487e35f828aa43b1b34260521b8fc2201c38c87db21be02bc2c190c30dfa097c06952198306197419c47f7896a1fda90bc7f30efd485608d81190055484e3349211832647528d8d1b10b55483e261918902bd47de36c91f6a41b1c8c38b520b8e861e52904d05d0985481e86f8712a40b0d84901c72702bd480682c82f8a3ff02d41e751fd83fa461a341c6750915183e0bf81aa887b184409a843c835b19740c183510d9a07fc25487db0fba1dc486c87f306720cdc0d581ad0d061a0485c808f0ac2170407185730ffe41cc3b0873904ee0aa430785890fd947ee09e82f6a37f16048df51f986c6472c06851f7961e46d42d551f58fa21ca28f9c731106947c60c58663067147be0df8177238347040b951ed83ba07ac0b951eb827a0be28f4c52523cf017486651e58e5e1db28cbd1970981478e29290cca3c304c40af51df8d9e0d8a8eec1930911476e2c083cca3b3196c23751d78162160406982650b5947561d384889607428c2bb4af796060fa457b51d3830a16be08781aa8b5316bc34e85a8961f07f48e84af795ee2c3a8e8c6d906c5473e0588363239b034c8e5c71b0f092bde57b91c98416461a8e3c6db06c5471686d81aca30f1b6c8c351c382ee470609e832aa37f02c41e651bd8e32034a8ddc8070b5946e60c181aca36f19a424451b58f0e20528d9d0d90e4146c68d384c28e4f1c9c3c251af830a196c8d6c3f908d946ae2c085aca35313048d3c7e3102546963d78712a347162c14151a18a4a44d28cfc0d3220616b28cec7190e59466e32d846ca33307ac0bc51978d0646563f987dca327463c8c8d05d01a5461e1b187850fc613028bfc37322c71e4c399515b8eb21cda02dc05900b607d28a2c6f70e6544f60e880d2a18f431c0d6505fa0be463a884c1d70fe1440e38e8814a1ff006404450f187061132407c65b101d43a605880d2a1bb1b3426150cb8ef21f9a862c0ff0bb20ad285fc00f0036049285cc68109fe1a0a858c36f228942b610f913ca10712a4841509186ca4242843c223230d0b6e10e82daa0ab07fc86e5019806642b241fc22322fd20f622e915a90773b0480c446b895611aa41cc6d3220520de1a790be905f12ac8b1482d8cce42e237ec3550df9209e09e9108903f0d3c87f481786ca43a2408c56721e1203e25590c48ec70d9c3b147e5807a421a3ecc21b21611f561b790ca8457086c115428186aa0a0213ac21f04e909e610f827884ef087c13b43a586d20e923c4c20720a9130625484c086f30d9c1bc437f86ce0dfa170c35305c1090e10e8242848308741204245843a0912141c355050509fe1aa827e87430da41d042dd86a60b72117c21b045d09ce10f82728463086c11842ab84420aaa153c221054d0d861a7836086bf0d3c1af435d869e0d721b9c36506e50dee1b3837a86fb0d9c1be438186ce0e02200c36b080111be255846e879b12bc1e64469895611a238fc7890e3d1e1e3c487868ef31e243bc476f8f121dba38ec7890e39075e3f281d68e5f1f9439747b78fca1eda3bdc7e50fa91c6e3f2871a8e4f1f94393400d8ef600323a1c77b0e851c463bd87108e0f1dec38346f78fb21bda387c7d90e1d201e408880e8f6b20443da47c1903e1f023b2c81f0ec91f2640f87c88fe720bc41647d3905e1f4a3dfc82f0f7d1dce41787728fdb20e43f646fb90721bea3e8c8390fa11f1e41c87c68f5f20e43d7477190721dc23b3c8390ecd04de40381368f9f201c3e747a7902e1e9a386c8170e191ce641387388dd3209c37447bb904e1eea356c83f0d591fc641e86ac8fdf20ec35647ed906e1ab226bc7ef09ad1fae3f684d68fd31fac26b47398fd2135a39bc7f309ad1cce3f884d683af1cdc0eb471f8e72075a37dc73303ad04de38f8136801b1bec00646f78dee0032379c6f300191bc6378800c8ddb1bb400646e98dd20032395c1ff095213043ee882f0e56060c0d5882d0cba1a043ed88390ee20b0c19b433586a20cd219bc351066d0ce61a8833888db12ac2364437895a10da21dc4ad087510e62568438887b12b421e43cb895e0f2a1e7c4af079d0e7e1b4839e87470da41d1439d86d20e7225dc4a9097512f625484bca0931084824517b896645ea25fc20b097d049e2598126a27f12c489f5135844644d288ac4b5222944ee1b8913aa1cb14bc872518f841243f28c6c6db208d443e2b3910ea1c70dbc87150ed8bb243b284cc503213142261129088a1770d4485d50af86ce42ba145c35b05150f7625b83dc890712cc24143c186de0f021ddc36f07750ee61b783b88c03089430042f586b20bd217cc35905f10bee1ac82fa88130dc4204434186ae0d02128c22304a10936111824c84a7088c12942af844a0aba159c225056510461b8841088170dc4205424b8446092a227c4b5089d113625a844c889712d422542f386b20bca17bc35905ed0ade11282b68563089415842b5844a0ad21c4c36d07110ef61b783bc877f0dbc1df440f86e2)) (q (ReplayFast.packedGroup 6 0x1584151873318f61e7c5ed83bc978f17043fd826525be1d8c2b08bc6a2ff321c6b892df17ca307c97e909896232c441298cd49623094c8bf47fb80824bec11742b786ae0d641ad87fb162245fc95f801b056e139412652bf86b20d6c125517f86b20d6c6648c691793092c020805d17922ed61328bb484a70d5c1ac835b05620abc272801b04a535ce1ab83591a3a326c6644b1186ae0d646b98c9b19a91fee1ac835b04421fec6888c871ae20d9496f8be5183e205c3c587950e864264588824d0a1e1ce42b08cc497cf04945f1c3490bfd2f6e1e3837c97ab023c05047fb8ff64afc5ea92df179d2f565ea8bd9a5be2f9a5eacbd50ac24b525ead17f17b21d8c2e38bd497b34b7c5ec4bd586b20d6c125824d25be00642718bdb077e11c45f14763a2fe0d9498082210fd21e64979835906b6092c12692df008e00642718bd517b20ef41e38762a2ff01041b293010442157c97f8b1122fd4c06979835906b6143c288825300ba2f5297fc04104624bee3a0879306e52c461ab8359053a0a6458852d5a5be2f1a95fc7fb25be2efa3fdd2f306b20d6c3fd8265049609346388c771912011c00c84e30a1e00d463282a318f60ef41e387630dd61e2c40b42a38ac20d94110835706b202541b9878b0e721ba415282a316211fee97987fb19ea4bec63b4d05a5aa0dca5dad2fd04591fee6828c71191200d45da8511009e0d9c110834d18ca158497f87fb0e6615142a385c70b8a170c36885a30fe21f2c1b9878b0f2a1bac383837f257e01f297fc0350a22013c3cf870506fe01f422a8c7ea5fb1d043c988169a0b1444027803325f608b439d87410e7a1bac38286ef06fe01f42a3845b1a094bee40b803325a949a69348546a5f348942a252b18ac21ce2826d04d170e4ac450552f78ace0e82826c42f209a115c22d8a0e8fb313f491387d8a5eb20a411652f386b20d6c297806904a54bc61ac835b20ed4bae2ab864aa5cb491c0d552e382aa01f2659c0910e821c3c05243798a220de2657c0950ace0e8a655c091014932a6238849c994b0d5c1ac80ff0bb20ada650c35b25d9326e2e782b0992f48c40524c95811e0292649c70d0e7d31862e6924e985b18a457b4bfb8c4e0cb25e1c511009e0dfa56fc0f5024515261ab83590a92325415890b52516173c6508c2d083a32ca2a4c54919664bc4652454998c2326c1ac8adf057e0ae46168c9706520cac0a6816d0c4e191c5e18cab00664b8c116835b0a912b7e1ac8ca906b62b1c1ab8adf18c2326c5fd8caf192600e484c827104de1d0439f870f10020d5c2bb80a50cf206841a552e1a5c20caa64dcc610a12326a654c35925d60ca46528ca902da30b42108c9a9953329497592e5178632a4655864719664bc620f8c9a99533184019835925d60ca40a692e50c4e32a41ad84fd04ca1f642a4c7410e7a1c14377807f0a92490e0649242a5df0d6c06d92ed8b720a4a975cc9719524b9c97281ed0d6e077c3618651072205e2974c5cd22754b9e9738307061a278a973c9cd061229c2972cca906b22bdc1958c9706160c3c53852e18d6e1b0c3254ca9a5c2325463082bf058230b465992e50d2a32a2972c357069606fc65452e186ae0d6497052e384ca0b04655864719654b86158928b0b9e30b465982cb18c14b7e1ac835b25bb017412552db8b0616aa95fc45b257d4b661a8865d0fd94b5e36c91f9840e47e2356c7870d594b56905822c8ba7175c2e952738a6649cc1c9522b816a48aa969c13f02e54a4610480b12522130a968c07d105208ba967c15b0e461f7c26152cd833a19d424352838d9a4a0a05cc6e50c9902de05b80b900554b2e37292c4a397472c1b052c98306197419b52c78c420bea962c211099549161049244a587082426152c18c2204d417052bf8262181c21d52bd8ed21dd295dd1950d0d4ae62c085aa8e5b201c39651c5a38a130a316d2b9200218b482252b98c5218bc80151ab8a7e46aa95bc149089d483e102920ea56b08140af52b38c0e18d2958c46320994abe07e80f903e94ab6369820508c6483a955c65b222d4aa610186cf062a0d82953c357032207d2952c19307561222823c65b0db6062c23787d70fa21e1c3bc882b208e42ec15e8680a4fb04d493e52a3837203ba3b9c3390ee61dfa92ed25d06e5471e10591c6a427124490952a1830a4412863c1fb0e361cbc863522f83f61b5c917529f816207ec90e929da0ba0342949d293032e0aba94dc04d04854a4e85a929305614a6608681f903554a5e0ff921ca52b49c40d55089856a42242ec8486a527175c2435291879a1ed63da87e0a51f073419b528d852e42ea945c0f3055d4a260a4844ca50f445c8ca918ea50b04fc226528389864a068ca86808edf0b7c3b786ac95bb02c40578adca32f1b348cb527f86e20dbc242527d8c220b7a93dc3ad0336122293cc01b023949de0cb81f4a4eb1cbc0d5527380d6034a8d2d1a501a54676069919d035549c639787768ebb1dcc3ae526f827e43c2936c29505ed49ae0c2846ca4d31bbc3f45223879e0f3428892230745499e3b282cea4cb061c19b526381421c443ca526184f2013492fc6f70ead183e083860ea4bb151c92dc6ef0f194966021805b0055495e02d8088a4ab465426151d58cd24752929c13d02e9494626d84eb0bf9493e28585fca49b1f4c3ee524b8402) (ReplayFast.packedGroup 6 0xf0c9a54c31a4b6447a5f4d25b06e51dd664585bf988a1c34618877518b62fa42df93251a9d2fa625a84b70a26144469945bf807213f42df8be921421d043c988171a3516fe25984b7043613f462985bf0ab60f0401080110072326411687410f260dcc68d4c9984c64dc46764c53807213f4384873b045a4284131825917d233b4658816d22a203245ea411d804204722dfc36b20e61ce488d85c70b7e0cc466b93511af51dd6622870d0eea4d8c01c84fd096612dc62983c307760ee400c84e31932168414790cd185e09646a44c99896212dc1fa80c901b60a348668bbd185e200e02690188eeb30c42b08c4500721c3427e84b1096612dc3ba83bb0772004400c802109c6326411690a104c60964401937b0ae616841fa837301921e543888bd49933158425884b70e821cfc387880117aa4d5c2b94803811e1ffc40190730e1e09dc64a827b0342433408e8bc502da32623bacc3100721c3427e8775192a1c4438787950e82330a3bacc451862158401c870d09fa0f0c9a685730aee1dd43a0879306e6343a3bac561007213f410d822d2132428413182590a6e4dec1b283730f1641cc39c93030cae0a742f38183066e0b443b28774a69b00e427e8803100a1e4c3a18cc3845a4284131825906e64dea618cc4518624d3466183c3096212cc24f534d837e330a97cc05d265146760b6811c9a934be41164d3983f64672622d37f1a9231149b78d390abe02441b493750e1a13dc992934d270a08b41318259270e036c9be816d19e633a420a8ce4a70f428410d84f7264a12c425a84b3096e2f745f78bc50b7e45e45eb81bf0a22128433c909aa70b4dfc6229383a64a4e0663e8c91082a320a9bfcd49268a31129a6c4b109661d0439f870f26994df6021913702454dee5e98ce32656327a69cd345264a34e29bcc1bf26ef05b4090534d900202942bb81a126994dd601c803b18e9428627e90a0a6e706fc092537182da048a9b7d3251a9e35842098d1a9a6734cc8bc8cb0a6db05b4044536b98c645e463c4d399a7233f420c8d40a6d3082c6adc6db06c242f425f4c459a92311461e803b0e1a13ec1b98c5b01221e3c40084b10966356c0d084a10cf235ca6adcc3d00761c3427d8d5aa6cf1a5424e53658d2a17fa6a4cd4918a54d8e25a84b70a261444617917918814d86058820926bf4824069535d896a12dc2898511193e45e467c535ba64a340a695c4b5096e329c8bc8d2aa6b3036c8a85343896a12dc65b91791a6d35269a18d48a6af03242d083f49a934c946a48d6f082a355a9a1cd0f25cf4c8c6a484131aad35de3cb878b06e535a601d8d5b814a352e388879506e5345607982b498af1424973470d9a2a352c25884b30e1a315c9a18d689a9735dc6a58c570846356a6a5cd77264a4d5c6a550f5a2b218e202fc05f21e94d5e20a8d5aa6ab13ac208535386620d2a9a8c0f3269f173c15a534d8cf212829a5c4b1096612729a4c0f302454d1e2e785fea45302d49145345896212cc9a1c1bf0d2a12829a0c1ff267f4cdc260470d884a106c6bb93231a951c0e3868702a67b1b642c0820726774ccc1b053398dae463c99bd1a70b591bc638686f0a66b1b641af5333a3761e0a998d2170d014cbe97a807ea65b104c9928c12a6570174021816d2653036c044532781ea1042992c4b509664c82991c5cd22654c8607a840aa63f0dc48764c0d981a45e45fe531d8d9a1a1a98dc6e109364b1298cc2c321754c5e25485e91072456431a53158dc61942329c6df0ca5151692d8544a627015c1204d9d8a4a4c026c6cd8d05820b0c6c54d8d9b1a0b2c6ce531186624c0a987c66909054c361f784a6a617489411640eb81220282046c36b01d6023437453098326122a983c09107414c16288804f06f90e862af83a0a607158488d530185c6094294dc51325354bfe2888546a5fb0b8c15952b78c464ada979c01907794b9e0208230a5c300e40198d84a5bf08841ac825904ae0ca4195816d0c8e2f9260dcc1b21470d5c0df90a2a5ab173495fc47122752fc65f88c04a4870aa43b0873a97e32fc42108c14a2ff477c37d877ca1471a541a54d738abe15da6a8c787104934c636a8635104a1e1c1b04d118daa0d8215bc4db056d33fe830824099eb191c1954c5d86ae0d649454c4786ae0d649458cf5194a0d5c1ac8cff188e106464d8c5c99ff33d42128ca506ae0d6415885cf0836354267acca519fe0a541ab8359251635cc20e8c38997f0d6c1494c7ba14615ca63bc09107412f3e5e78035005e30125e7cbcf00762ee2634c5110a89088611083eb06b60fb41494bfb8eae1c3c64a45498b9a44b2110c54925e208825edc08f19712f663cf873297931d3c1b9422184422f1e5e384fd09f631c25e3cd110a12321a110c2210a912ed6411815a96234b9c5374763809e01f215bc4eb0bf10a8e0a68bfa84a7003c00d812284430adc110825305461d8c64382c119a91d8e12985dd06b21d8c63482bd25c231b23b1c25306b20d6c1608bc8854731c41608cc884434bcc1ad822119ea3444638851125be2f3c0278265006608bc3a0873d0e0a1bbc03d92430a89088615b92f3162217048bf822118ee0a8c9798d310ec6158465f4221a2fe08846448bd9054701045da4221a2fe14442e0822106ca0d641ad8bc725be2efc02780350496093400c84e318ca))) (q (q (ReplayFast.packedGroup 6 0x49f29f1c9c9022a27a20adc32302b51cd63f9873482b711840ad4335852e0cd29f0c18503ad420e0c29082a7bf04c430393cf88c20c749e74fd3857e3f4a967c6cd259d4f763db8784a7b71394275859e82b7043c101881f0f021e14391872f02b52ed6097860917694f6618a8af6a7af4b643be414585ee0bd40a290cca73f1b34086939ea7a71aec35f82ad27a60bea9eac18322094b3e102845f02264b3a9e9c1e306814f46111822505e94e7e0fc84c30fbe1f7439190d902b74e7c0ad529590561a022ccd2c903064a522cac5990b29462608784bd231205629e7c1130bde2ed29e6c4a107894f2e1b8836d088d4f2611283710bb213d29e3d08506514f1609e8327224d4f0e1618f008d37198c0c5846c8c77416c22646378c761a6c31b46f38326070209bc1370de54f062f48680a77f07fc4be53bd892212229d3c44d274e111a9ddcb990bde2c129dcc48b03c6113a51bc113021e28da9dbc65b030a47ce34091f303554ed62f88af68cff20743f9867e9ab70c8c6ad467f8bd619fa933d2670f014ece36485e90d0d4ec60878160a75f064c2498488a75b12548ee46f18de2029240dc81b0c692ed65da8634a7571b4c26153a98fbe1f0421453a38042006c063531d82920bea92ad2552639452636985eb22914e1e09a843a947f043c0898a3ea6271acc35f864aa2cf459c2605009840a08044c5479fa0124e8c3cf8f3e9e0b06bc9c3467f8cfe1a8431a479f85860b2c782420f8f3e4c4a05dc20f01754e9e0a1840e8ddb1c0437644838912120c0cb912c90371fcc40d53a58dae130a9d1d0091cd54cbe019932e9047208c0af467b8cf61fb29d0c19d032a103a855c0332142013c855538582920be2117c041045d33fe67f873a9a0b010468253138a3a4c4a741ce7305823a0a7a9ce7b057e3d4a7e5cecb057e3f2a6c6c0fb2709324e0fe881e838b00e45ea8c93045906c60868156835f36346cb82bf1bad05860d781c3036105760b081c502b945a608a9168a73f072c0d5539d87ee10a2395c6cd0e554e6e1878b18a7332a641858a82a72f0c94501539580ca0942902c20324094e4e1618e5ca723431417d538f93b2117c55d538d89221a5a9c5ca0508be2dc29c4c19d068143ae03490cc80ff43ac03f537b80ca4dea9c3cd8d1b5d4e1619d82b4a6ff1b4c102846309854df672d874785863b72120c74704811e7e3a4879f215d4dee1748250a6eb1da49604d5b8406356a894c65f0745356e2318d5a80f744a403d50f58c56410a053d2af0821028e87a84c28003029c00080a2a6df00d403d936ba1d6205a9b1d15909854d7640e880c8a8b15141b9535781c633b240cc8190c694d360c68100a4bb13ec92e50918a02424282fc20720bd49de01d8372943b1b2493b4a19943228726a7c2091a9d4d2e01c822c8ca70d5c3294d738a0235ca8c3c209230d20e62548838a1830d5486053438a124d0a850c03321414a6e12f929aa5c3010497052a589264a928efc1fd23bd475624891d4a423085486b4cad89264842408c21f10211f9610d87e497af2f5c656534380820dca996c4fb102d4c5e04792d18ac209da95dc471077d4ac60778124a513188c944451f8a3e1484362527788ba4c5a92dc60905bd454626087b5079d452695d9296a267064c243511f858a0b246d744038cda100a876c1e303b60702201c1930806124c24350e18ad20f02031c06303e9417e1ae90e10df940268048fd505963a62804c2c1057e3b5a7ddd00905823eea80cc22104b209546754d7b8ba60ad205dc4b7017607d2439c20302b521c6438887309e933f60fe8207040625ba5d5c45719f928965128115021e278a512c9c5022628e250eca1d144a287422a8baa8b2b165427a4d4f815e4a748c748378db620da6a4c0b10b020f3a6a0c6dd0c9534ce25992769a5f160499c4cbd882e108c2108cbd1a4134ae228882f249a12f2693c1ff035533f636992b299db17041544bfd85960b0c635439b8a660e6c5fa85bf17fa4cb460c4cbda646340a5fec39b0a6616fc60445f98b9e17e25ebcbfd0a6616fc1cdcced0735135e20d8d468737349c01e84fd04362f5c1b38c99096a12cc25b8d2b193e3484165841d1a060dc4876840b2266333406f802109ca16f427583c119fa0e6c5e9913505ae0aa437a84d70ace32f2695cd2709fa086c0818bd706ce326425a84b3096e10948a48cb706e243b4205913319ba037c010801b09ca16f427582bf0782350469582a919470b5c128439b89fa086c1b3804f19461cec37586e90e720e6c9824d2b8dea135c2af8d7a9a4f33b463a8425192133b667693231a0610846a34ced8836105c6844cd78f3e1d025ebcbd7181b12d425b936a97af30345eb8d2a99630b8c1954bd799622f5c0a88265020607840f78173096212d4661c9d708a22752658c38d19f234ac210838d196214cc5fa93451a5d32c69a18c0d084634aa606c5331819328e132822e993314442898d2b0a22144c651934326463264209935c994714442898533082a108c64c932517e9326625a84b7194645e46934bd7896a12dc5eb9179178930362df84b5096e3032645c25904ca2f12642c7070f41319e02692d097eb16fc5fa4c5b81e64dca629c20920bd311610f84f725611dd615983408b7f1dd42df8c450e1a3214633856109ee31d401d90910cf2) (ReplayFast.packedGroup 6 0x4d02a65c6e5227d48ae05a922aa2b7087c8ad45958be617d42ca455186b21864362454b8aa2152c27a54c7a98e0b2c1608e929c7b38941608e3ca993187c22654c79cc60b0c77f496d8ba60ac2107c431041d23c69da896d0bde23c29dac5e9276953162ea85d10d89530e2928250a4e30a5c93854c183f207ec4ba45c98b96172436254118c8e441a940c2070daa50441b051a38d9a17c432e9281097533a605a91a299cf33a467381f4a97f162c11a86fca97b43643bf835ca977185430984f48e4f0c7c39351cb840e472aa5ccfed1ff610647ef54b7864e47aaa5ac557262952ce10380772397472c069472780ee4ad4393918ca95b153ca5646658cd2199435c8d410bea4e9c1c290d0a9631b5c96154af87660f72a56c55521a152ae36e8696a953430c3ad90c0a94f1604058919ea94b1b4496187df0fc22074403863129471a9c2d653939c120b0c70e4ef3a7263bcaa50c5032465527e2f98d40a93b185c226549b880e122aa4cc52b0d892b162f78ac4a92f44440e054958dca132a0c7c11b02320d6c8bb81f5031e4852562caf70be22b12a49c223051552461039420a43f487c17d547f840e0d8a915c58b245651fc141548f87f240e2a46d1cb01a118de1038636a917173420454898b0250829aed35d0b59521e3679331255150662b583b885bf1e043be87690ee2506416f539182924a2484290eb27215216197908ea90715442a590d0a90304f4197547f8f6e1d7aa3ec39b0e194d0636b9340a8f71b5c3668b76a4ef13ec93b54678a0249daa23c509288d3f3e3698fcea81f0804a0753f38da24fca8ffc58b23fd4eb6281934aa70b19a49d652a58c464e12875c52f21d549ae33892a4a4770d6c91d4ae7a4d62b9a828d26b20a12c7ea338b1f28f62d3258fc30706422c7aa3dc30f162550b6a1693a4a8f351e4131825d1dd151e679882551f09482e90590989e4f3c9ca3d9479169951ee190832513f13ff612e82631dd53d967b28ffd04b23c42a3cc31f142551de23a819ea8eb15a41dc547387064a22763c83b1d8210842098ec6a8e3057c393835ca8870174a21546f813211f40cf47fb8a121feaa36c2591d8950d6a3694351cdd51b620c84251cc951ae81482591eed51767318e7704b23ae2122c0570489408e7b88f1d04b2408aa28d45d060e0c845934dbb9b76514413282571f1514a6294824ca8d327e422c8b449437114450d515b8ace456c40851a98dae46a42d54aaf88aa2aba184c9d3151e0c2453f5467954e2a3c1858a7e9b7f36fc78a94671b5936fea34946704aa36faa34cde104ae3da2a33c26104b63bbaa32cdf91b7209646d354639bf63e1c12b8f32a8c32a3c41b8aa2a89b51347c78f3d04ae380aa26d44d1b5a09646df544d84ca5132a10d42123a1517ea10835ca8bb2dc41878b16a84346d4a1052f7812a4bda6ffc4231b2136ee6dd8da904b237faa2dce2704ae38caa2cc26104ae3daaa2bc25b1de151566c082591b0d514e713825f1c31514679b825f1dd53cb62098f2ca89f2a8422c89d29e4f274c5538323151d3b96793825f1dc95136777825f1e79512e74f8eaf08323a92a1fcc571bbf482c9a14dbd89fa41126ccd4491b7a36ac6cc825d1b3d36f66ef826304aa36f26efd43f1bbd5126a24826704b609847765449a8923b7c12f8f12a893099412b8f66a88f140427d8f3ca88b13f42818509204d510e29490cca88314a414390cca87f09646da543d8a2650ee12c87d8a87350e4212841b1fe550e67f3841d1fb950de9ab8f4ca86b106c79654339e3e3b8412f8da09b97372c12c8db0a8633c64731841d1e4550be6ee8f0f04ae3d8a99fc6d7267d40ee8b28a989df33be412f82651db53be677c82571e950f6e1ed90cea06b415c0bc407f902e00d403f5017a06a407c8158415202d40d681a8413083e40ea81ad043083240d29b7c50526dd03fe2ec80fea4671584047923301414fb6280817a939327249f6542d8dae4cda999c6d926662c3aa15c3111769508ea158b90a7df080c19193fea7174e2c2309422a7db4fbc9f6542b88c2283aa14c45f138d18de36a863706c1509e957840aa84b082c10188749d873b0c20c8eb69a4f06146934b25975249f45924d058a123412a11c45d1401508636c85aaa3631b5c8d8541fa36a4742935c36d072527269f7820303fa272290cc65b24d5432e94b90cb24314d8e0fd93d4a4e342ec93892a097571b4c22b9363175550760f181eb0136415aa0dc56907a60ee292dd25b2833072c19b54178bd211749415195a32a448a31bcd510c6d505686292b6904704c441192b2a73f0c74231939ea827123c8ee4fcf8daa3f3a56dc0b1015e2b6aa08cd512565503e10181f912f9503632d8b2ea817082c2615409822617c421440a38da6181c22b80a281ff03fc2075407891a1a5aa02c6cd22a14bd697a807ca807158484853b98d761afc9dc4599852e1662a00ce670072384a7e7c6c916e53b467688f37057e3f3a9ffc6d906c14ff627484ef0b3d4fee07a811ea7f3149c1c44f079cda0b0c78353f795de2ba44178af0a7eb173c15953f38da61b545b74e9b85823a6a9f8c01b071100c601780311c254fbe10581ff040a27127e5cfcb1e6118ee9e5863aa7db28040fc8a4ea0a341442938392a7d715a41de53e9801e004406353e781f60cec15753e5852e)) (q (ReplayFast.packedGroup 6 0x17c48f9491986da0dc4488c13f08912156a88892b10aa542c48c836d1222248c1c985331a5d544649588552a16544448c550b8b3a542aa88c06b2a1e248c488c3e91221464e1049192aa1f0824a86c0b12325542e1b6836f018a0f72a84c3712a0f40cc80d8419207949fe0c9927ea0f7031483d472788b21c9aa82d34f218a03ec09355038baa10225dac5e908c22ed2a80c55729a953fe1939252a54f083495346f3841a1bcaa7ec18b08dd53ee7918fe7058a3af2a63d08b0381459e0ff9166a32f07fc8cb48cda98e2332a7cc315060629f218ec31d14e128fe7678e6705823a5a4e5ca3f139604544f554f78dba1942560cac113b153d67f68e66a9e7124409354f19e363ca420d8e669753117c5d44e699cd23c72a77c14325c553b62e6840ea9d7025c2b654db8d7e1acc3285447a88a511c79084f71e3d43d62f985f509e940fe87a903e95832b0418e8a78956711742288ab2a9a33f7420a8fe6a96f52dc766841f1db152de2108425208539a679784131e5603d4734544b8a56185c1c4543980864dc2a0ac61905f54f8675c842320514eee22e8b48a7572d2422b8b44a72f00ec27d85130a894c760a48388a5f7431484752e7827e4b8e30b844a847f061411f52df8a4a48b296bd09f26854af61878ae0a34f469c861480b84124eaa33ec67d1016169a916c13d272900162e082bd000942ae311931c986330c499648cd919a3c8a6b2c47101fd2fee5fd93029abb19cc1a04d43852e4a3495e927c994b013465243ff809e0dac37586e907fe2f0a115c22b22f133461458292998309ec1494ca584b64b8a63fc06b06ea0e4a23bc56b08ee0efa60ad4c5081d2ede04b83d5077516c623b94188a2f1734238840e866702c40fe834f095e4ffc99e878527c20cca1e6c619296d0d36229863886671e0c40387850f6e1c6c36c82072572160405884f7079a03442af809d0aee4194a6742a7a82a423a11fc1ff21fa4934236423d8dba16c4a6d421d89b613ac2ff40e984ca42aa003c00b1aba0d5c1ac80071aca03a464d8cd081d333042b0850106ca088460a803b011e31fc07481a1192a1c2438790730e824c0c98b821d046103a66608c1518fe023c01d85610a020d9411080e920e64c0c98b821d25f6426210ec21d053a0a6c39c823f0dd103a61ab87ff1ade002633c834a800f330463f80410832350c6528cd1245a17042808365044208745db834d0ac208c439d87410e7e41cc3b087390e1e200428b823d19da0a9c00480e9066609dc11c8c15192a001c2bb423d844208f498b8c14a45b0b0463f51a5896a48b20e3c285219903562228388819f033c0e380d48e3f0d4c097871e9fdb3cec2118f2e83bf077c0f68172885b130c21687bf0fb93a9e05892d69a9702c48d28d4888df1304926846e8ee72c3c0c187729a3b0eac2414d1789b213942ff4d0b846a02bc2c186fd240e034a66fc6190ca133262c18cb98dae4cdca584c7188e6102261cd439289530162f48a7a97b74ed49dd4ac792222434015486f90de21b4015426d8a7e09b2076c0ed29a128a635f944305f12336a638fc3057e3af2448c50909fa3f8a28dcd4b0001134e7ef8fed08363a9a154c321272d0a7e514831f16e9090e27184db0ab108ee27384df0ab108de27484e10ab108ae842905281cf4a2487592a480a7186417b4007807208ac39d9073262e09f42b085030e7e20043b090610e8608740e2909503f61b2c0738243000e014c973873681cf134c28d82a90fe2039c0eb400b801633246388cb9180a345c98190730e7642649d682bf05820ae461c8d1d25be337a005ccc918e20d5c602803900160afc1608c391a3a08dc1a586951a1508de0df8d0a8017002c1108c71043a32e46028d1717b6426487d873b046e08ec11a88910dd108de6388c051a2e426439d8cb921f62f6c110821d06b22334374823714dd002e1ad8359044231c4664821d00160a7c1528ac71972301468b82710a06426439d8739047229ba664cc4719914b9e2e19108a52b140c63d93aca4c703bc02192b1024606d484552558406081c4bb4d6f8ac215da002c51305b209742a387f520c21d8412180050551355e9188c949a1f087c04786e88cff343c33f92e71add33fe93188168cff107c6ab44cf8d9e0c5c40f87810cfe1dfa266c6cd24a909060478cff099e1334120827699ff08b467f873b09a2496e8398276a44b13f413290a1244a4bfa67fccff04591d9e18282970cba1b242f592950ece1dc492d528383fe4a0aa74d4b1217a4ffa8fad2a123ea20ba853ca8f0db21b6c85354e78c2e111aa6ec35b0b361b128e2c1ff2389066e0cd94dca9cb04fca71c20d02e553861a58683259a0e9c25354df906a1e1c1b150f18c2e43c26a8cd510c6517de27084f30bed53760cb802aa9b3536420f84151a1a11c468054d99a0e10646a284711aa93566a6c8d58a9b7520c36253fb80864feaa6cc41f1a25113e0f5844e8d07067434154d78cda19c427a411d80220472290c5210c3613d26bbc28d21d50e9601d8d77073d025625784ab012a159c1d254d58dc6185c325439f895e12ac1cf42a78b820b0415354d38dd60dea1cec4af0956157c1ce4379895e12b41bc439f81220e7a0c3c04f06f5024e839809304f2061c37454d18b8e0aa2893c61b250902060409126a99f157c1d154cd8b02) (ReplayFast.packedGroup 6 0x89411188f710920a2c0f284cb26364b2c36386af12a2253c48683410c12081c185836127ae2422424c6b32589169e45c884910f607f42d388c9068a22dc4598ec706ba1e1439793d482bb043403b815c8b4f212433c85a7119121261a188b710c60d2446488b3117e0a4442448bf8cba22e436782071cba1dfc3f988b58be21a02431c863116a0d2443d48b59166045445c88b303fa231436c8ec706c21e143978863068a45bc45b486391923b042d3c87b1166169c460819d0695169e45c81fd1cba1dfc3f987850ef61cbc3c087691d8e088c0c2865b11be448c4b281ab08da231c43182c307ee0f3497388b524fa22fa2b1c5630ade169a760cec111663b1e45c8223062a0c5c17f8863118e0f3445a4ec19d821dfc3f988c511920d0c45b88b30be2197488b4ec191724cd44624e85906a1e1c8ef4e5d91720894111881f25520bf417f886322ba22d26fac65d0d96060c0fd89229b87080403b815691f716e42ac48eb860223ea0cec19d11d536c627084f30bfd349e36a91ca914f081422f84c28d0f229c327861906511a1634386990d0908f600b823c958f043c0898a3a92d3160405a496184be0994774495f88363fba4aec51309fa09642a345318c2a14c241dcec110763b1c767495b8d9e4cc41af494183d60f64a4e492b8db6472a2a5c0170cde19cc2a54919806a4242480c41f082a404a47dc76927c923c60ff81fd03f62692475c2250cea0d02473c48b090a19a425340b58db24cea00bc017016922be06d8d98914f1b8c97548a58c3252d2273c61109cd223e24b94ca90f302c49af42d99b860b646d84877869e06148bf48718c320be242cc5ef062e4a0242ac03510b101e60278078826704cc376c6ed00f913c610193fe89db1e1ca3f44e787f24e1a26fc60b17850dc60868d2686db397474282c11d1d047e18c832515ed00a61049190803f06248cd4017803e005c48c892b10f1007e1b68371002e11240ed88a527961ac42658919125621dc2308968802f007c0148017024a22941b88025a0923adc20b9012803f047c01288a52596007c4ad84df11f6229c4738301106e2b1a26fc8a7079a45d442a88e7062620da00fc8a5259649fc26f88a506e211444af88eb07f222bc00f8327079a45d442a83131fdd007e45788a5003e139c1b8890104a20c047f78f2b1efe05b412b8df489bf2294965927f06e21144824895f07f2404a08fc025023e1144452927f09e2137c1b885fd08a625a44b0914111e2523a08fcfeb12b60fa44a04025914a13c426f84ed09ce3eac012887112b6047c965895c823f009444784ed09ce137c2788871114a00a400b8371023e043c4aad0491d6d00964aa83e908aa00a400f8025002e21ba4aec46112b93fcea68841f08263fca7fdc1e302e921e622f88789fd711744ae4fab897213c426f84ed09ce255422f88709e531b3c8e54c7b8db216b243cc45d10f1259694c924725512556228845510ed25360c29166927b4b94a3f48e383fa06140d548df8cb61b3c34048a58052005c1b888a526e63b1a461c1e90d8922f678d8f2908323cd2452c4f109be4d92117c509045d225630c82f4880312b42558400911b086c01c809124410dbe1a58683094902d645e836f112a02d444688df09e200a426f8017024a17fc08a86951d91225605a8029002e049481b40b591be02d40148017069222544529371206d225627884df0bfd0dbe1b7834909e2137c2ff9037112a54221b7c4f10052137c00b812506de17fc81b436f802e00a4092903706de1a541e248a589e200a41b788c3058e0ae47e6902f20420ad49a183310f1622947d548c389e200a41b788cf1fbe0ad49a183310f1641cc46148cf9f620b047fd48c39fd6443c7ce48bd86e23cbc44a94f0848300e412048bb8066140c63d822c914b41cc88748a397924c5a44ac029002e4dca449c5090459217e2808573211a205a42cd36b00f9211635c86af0c9902d656380b5108a216417e917d027a217c44a82ff1125217e09e8313060e233a42cc0b507c6217c36c83f107d20db41c98533114a21642c085ad102a1e1c99a484590be02d41f883e307d20db41c9853311462114452d33d1279211636c8859108a1604101933a914702d41f491251145217e05a83e906da0e4c2dc894c847704f4193917c816b2b1c1b683930b7225941b683930a6616e4452885f07ce0a344aa8ac7047645d445788c3016a1b648618809102a437c3c390c112020f3443b8203063e4ffa42fc8a5158e217c1b683930b7214cc14988af2a16255499e831311d5229636b88a528162b1a452c6d706da0e4c29985b90fc2201c2d685830b02229445d83e7051a22f245dc3f52a1622ea452c6d706da0e4c29987e1100e16b42c085830fce1e1c1f683df10b222f4104885527fe229418988e2a53b1b5c94e94b09e071b5c781529d8b024cda4b2d16512c940de1b88ec120423b3e767841b206d2b1e5638029003e009400b929c958f2154149801f002e00a40128ac6aa2708240684ac787d62b1a94ec3ed158d4936104929d098146be0ff86cd08a246bc92684c290ab0a3442a519f8da202c42c0853f233d516e1758250a8a708248d44f3ba8a60994a2d4f03a66e12ea72bcf3b1e060af47884e3d9c7a395aa88c581236106b694b872b035924ae30b93ca90ab0a3c42a4923822a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f54384870f20e61d0443442d986020c1c46a42a1803a089411185c510a20b6476d8edd1dde21d41c8838d1dda3b841508ee290eb088c064802304f64bb46cc42d98b8a214400e8225044609844448db305b236fc43a94671b6d22261318851003a089411183911eae3d2c7c7887528ce3dca428c01d0446386413082631b020e4471945c5803a08941118f4f1e8a38bc7b488510b8921d63c5879520e61d0c434d303052e4262428c391071a3d9c7af8f5d054314441b394670f1641cc62282a12605171600e82231ed23d142b08e2f1dbe00e401180af1b6a09947ae909110be1b2ca5445c386ba170c3c2401d803a1714011827b07de0a4a2e2c3f10039169e32580a38d1a17fa00ec223044a223c85585c505fa008c00e891b123e028c14889270dae214443485a7111204c490784c304be469a428c5c5003a247c0518291124e1b5c01185830446089444790ab12360bf409e83cd05f624bc30184570a7e4d7431c40a38b8a007448f8223044a223c855891b05fa008c42880af041221d41e6892f0da6115c05184c304be464243ac91f10a2082401180af12360bf4434888924712176081885b82fa06aa00ec5c5004600741118225111e42ac17e8875079a23f442d80af1256349c4b3485b90ba218442d845722c923f64478223044a171400e8875027a0bec30183cd21560bf412f88fd2392217247ec20706ba1e0440e91c912ce256436a834c90eb088c11290ab05fa169c1ae87850e3623f48e4887491fb008c47e80770f1123f642e885b08b2459200ec88f0b8a0bf40118291003a0cbc2d3895106ba04a43c1880711fa459443a89631cba097c49f48fd803a223c11182252156472443a845512b123de093834a803b0a441118225111e42ac00e84e9079a08dc04383e707120e4a447c5c505fa008c11a88f5111e0a4448193350f0a1f8c1f888ff041643f2447c5c5004608d447a88cb06560ca417e884d040e0d743c2877f0e5e1fcc4478343069223cc483865d0d9e22d2447c8f5109a081c465887f11ee4a8447e819d11e60d2c4a1888f11fd171601182351b96232c2e2831311e93a160c1865d124517166e58023046a17141118e8528923b04011823510fe232c0138015024a045475582591cc13b06011884d015e0d2447a8f29120d3a16011827b25d917166e58023046a23d44658313044622bc47a829112061b641af8783100e008c2c185c49b9708941118895011222e61488237115d0226112822322ba005400e80891b32138444a88b88b871cbc2e14d9b9df2372c6cd4e5d840651c2155c5c70555389601d8e2498f70884643825d18d931c62ab86172629230e71782591c91079e0f388c292cb124c33b4951844a088ca0a484788be211a4a7c20706c1250e0ff93d4927f160c63d4909841653a2449c0411125035629580d491b7175463848c98cd24ef2040c13b0101231e1059254918b065ca4d48b38c26527a44fc6db28f521e600b827b004645da423c1f9231116be0fc85ae8b8707f49504339920e0ce4742887e867323cc46f819d11f909c619b82710671169ea12891f040a21a2277c22504460d8c1af91c704060bf445585a710e90b6e01d8c9484e309c416d40238046211c277891e8b4f0c1c8ae88fe89df0d3c01185a709de211c4a984af051a21740588207051e258c36c91d10f0a1df43c1871b0f6e201c2e188aa908f169c1468879108e082444f9143113121e644f88790a6616e48b2889f0b4e13bc4288915253a249a43cc89f044623146cc82fd26d2214410485a709de245445989270dae52c42c088790fc225848dd48c5913e169c277822300d651e49b48851122a082443c88b30dae249a460c25b1dd122e627488fa916f14fc2d6489f8b4e13bc8e4889f041224544598927116e230445c806b2a19230611b838b117e114448d48bf827e527245cd1c9113e22cc49385a709de24542c086d7016208241c9837522a122de22f886891670a3c2d3489fa39221422e2c5330b59170e0698225044616046a492b923b6475c2d683670a6613dc29b825f1df23b748ad85c30b8a1fb2444c91f10d2116448d487b8162472a436cf692002096478a402387d2008a431c20727fd2126190853f0169210e79d94551afd17de35792c48937081ca44402387e2215c2d380231092126c36c890c8937222424d89510b4e13bc49c858103f602c4421822504460d14486889f12122c3c3c2878328424ccc38d87b7100e14cc27b853721d2476c8eb8ef904be456c76e829d11b5126e2d384ef127216040fd80b11086089411186cb121a227c8fb91df266615c43c287830a6614fc29b871b0f6e201c4a790e92496476c8eb806b1df2097c436915b04763b7447b829911b5008e42b84ef09e6009c011848f0936250c4a8840f0cb60fbc4a586cb0bee21ec486886d040e218a43dc4ef127202c4486889f10df0c7ca5948639272160405884af003a088c27492e7079a24fc1c488f70c220d4c83c87f10e3649ca2fbc49b091e13cc013840f0bee06fc41d4023804621261f7894a89df03142ce94928047215c01184ef077a24e425785810162218c4378849292521be1128223215624fc013801d004600540f281eb05f6180c35886b90c3244fca098341129e21bc4a189090da204c410083510cc6062c884486392721604257821110ae) (ReplayFast.packedGroup 6 0x3a42476c669271923a63848c9491cb185c3264705a14200cc39d87410e7a418438288ab8dde4a6c16b88aa91c3061494c48d592aa3b22468c6d70b59232e0579192917335bc8328cae9133008c44c85a1198122ae2a382a300f9226645c8899003a22aa44cd1c9113122e61f788b89133007444c48b987d2252a447c19d02e5222628585fe80c7019c03148838aaa153c044488189de070243fc84b03811a1e2ab86868187030c015487d83a2057a43ac209282d11be0c281ff08dd21a628585cd0c8e17f2432c4472512186c159486197b20df219fc33f0695215e22891648e07034c068804f005e024403e8703014921462939498802f005c87a484d802e535a290c0170a41066e00b819a9097005c91f4841802e52b2332c0170cc920fe00b94828ec3005ca5d418f802e063a3adc0172401165600b85948e8f005c81a4685802e507205bc017016d163600b921489eb005c88e44ef802e4962270c017107d0ce600b858c85bb005c87b42d9802e4342155c01720e90a8600b9058833b005c82b40ed802e416a015c0170055022600b84f480e3324c90b8684804f4e4c715401d803a022403882d701da0cac0ce8db109e6009c2708223002a1a545f38e7c833b06741508db1068a045446842a19b620d141a48880833b088c3238bd70c8a18fc17e8221004608940ce82a11b6219e41a4868b10fa1b1414b81170af638b47ac8edd1e86417ca5042a18ec2220a0cec331044206841a5868b0d8a15ec0ce811511a9067601181fd06ba417c3c0877d0ed2437c674828303a20b7414b884b07ce2382076c07105ae0224195807105ae022417e801d004603b40ce82d90652235443e81fd06ba1e043be876921be4b0467488e511c20a4630b926e833b03b404482fd003a06740138223002a049446a887d1d02396c7058e7103fa42641ae873b0f0a41cc397916f260506760138015024a0a82076c071011200741a4819d05b203b20cec2d70652083417e8221004613cc01388d511de1b3c1af87810efa1da486f92c119d2239447092e7081e064c4a087f681db007415081bf044a088c277801d04463e32038c08905fa00740138015052201c419388f5119603b416c82a1024a0d0c1a488f3120e19742f8895a81db0a440448071064e232c00e822301da067472d83391b61067614880890c8e01c419388cb003a089411182ab057e3d5c132819d06730d2408a887e855703b414880890c8e00741118e7f04ca067434a8e7c833b0a4404485dd00e20c9c47a82fd003a008c48386cf06be1df486f8ce911f206741f38ec0833b23d41a58331067103b6279802709c200545f340718522022400e822504460ca48558951025201c47778f5904323a0415f88e510ca03b4428407184460074013801500e206740918e0a833b007411182251c5a386414880890652254409490ab02060afc3ad88e501da2192038c089003a0ca41118225215601c43a38219033a13cc27085ff0446089434a8f55057e39f20cec22504463b7472d80e30ec206741a586951dd5067611182251dba3b6c27980270662067498184110eaa3b9c37a82aa8ec313cc2708be28e8f0074013801505b2048c15044ef9eaa0b0477542d9844a088c16c8ef1057e3d6a16cc22504460b2c3a342a1844a088c7418e5a8433009c00a812280e30a44044832912a204a411182252156009c00a88e510ca03b4091807081db008c00e808911aa0bf4101835d0efa437c67488e10446191c0768e5d12c23e12076c45907c623a2038c01d01120a4401188d505fa2194101835d0efa437c67487810e9a1c8c1118225065242ac472884112a204a403890990e761d843cb9307043203b4150935708aa21ca150c4f3004e088c7c18f7b082211c47c64219a1321d043878039004608941118f43109a2f542c1905e80e3022417e801d044a08641118edb1dba396c7788269011e00dc0718071248233b2148c08905fa0a8449782d9266a0d744b582070522218216cc08905fa0074011827b0efa437c674895707ce0b6414942a1854213ba3adc225044638647168e0b0eb638d2428c22504463bbc7ac8e811f261d6e071875b0fc9213611282230a06426439d873f0ec2200484a8f43286e39c23adc5c12485171615f8e7089df0224011827b05260bf400e82d985b20fac0118857121a24e42c5905e85b3008c13d83e505250a861f883e70522007401193f3054213bc3be90df07da33a449c42a1803a008c493891519d21d6c8d5408984460a8445c82a1003a088c16c8edf10a2171404488ca8b8b0a8400e822305b23b7c428831b0112241216cc2a1003a13cc112802709c2088c00a884d0b8a21447a782d9003a088c150884d0b8a21447b485031c5e426439f880115ee21a411b8f670a7e23b2434c2231e8a168484a485186020c3c57b484d8542088c45c45c58112008c42680af0542241400e8225044623d4190820706ba1b547a7905f0f02232c353881d058218cc1328d26854308941118895054217144288223044a007476e84f3004e138400a88cb05760af472d8be71de1214600e84f3044a009c2708223002a232c16382c505723d6c5f38e728b8b0a841118225112a232c00e8223044a3d3c76f84f3004e138400a82d9857e0b0473a8be71ed50a8600e822504460a8416c8edf1e9e3d147178f690072)) (q (ReplayFast.packedGroup 6 0x247e02f92a2905b017c95744ef80be13ba3ecc05f2475016e02f805a8e1b017c41646c580be44c2360c05f21e50b7602f82dc8d6b017c83f467f80be41f2155c05f055503be02f80ee8b87017c36241f580be07d22dfc6c92781135e230942a896b07f42e144b1841a43b40ba40a780be531405341f3940211444fe41ef9986117c557417180864db20aac7610c99017e0b8815500be0e440f78d47083616fc60c41ef82e2055499193251ace1094627417182e205540f98413197a4c8c4ab41e188be2c2a0aacd0903e6055463d8c3c82e30e4402f4155997a342202fc05f17a6017c5f0817105fa07bc0f081790d6a12c425a86c11296017c5f0932308262f7202fc1710cfe098402f87fb1a1205c40aa82fd03de07840bc84d68cff19fc3868c2b268a320c0b882fd03de07840bc86b5096212d4360894a8e1b320c0b882fd03de07840bc891f181905c60b88be1190600cc02f8d090a120dcc60c920b1ac107a639e86ef18d105c60b881e9125e2fbc4938bc100be189c323870d125632643ec804117a524be4978423177924be992841517b924ae386895928f907a60b881e9124f017c57b805f096212d4291c45d08a62c2a1cdc4dd0ab107a60f4864703e732f40f98d2118be104c9928d5283e732f420f841526b630f20f4c62700be1ad4360870d0c9632641cd8959125e00cc3ec417183c207bc291810302e207cc0f781e103d2339c48f841719c9247e35a84b1096a1b04991894a8a4707cc0f781e103d230dc2918ce68bf300cc12b8c668a4719fc0f786b5096212d40f086c102f228649a2864c89af017c25884b513d212ce22889e6883b478c147915282a713942fe405f82a6017c33f841d231625aa20ec1530cfe462c26b841d0826017c69082cb1879107648f84d682a719fc0f781e1083a05cc0df810309ae017c0a984b301e6049400785f9083e34dc2918c288bf3302467c85238a4616fa259c4d7096617e20a9c41d09ae12cc0a9891f8966017c5f38c9082a70dd41c981530bf3017c4938cdd082a333a0a9c67f03de07840b981bf029a054c0798125001e367402f85f9196e107c64f45f98bf22f4c6818c13190a2f322fcd3431a0a1e2c12b86eb1789135e20e8153124e19fc6698c8309ae313c0df80f3024a306400785bf1b3a282a20ec153124e19fc20e85f919a6313c07981bf008646722fcc41d00be17e44b5841518bd17e60a993790cfd10761c884d700be1ad4360864b083a275226bc05f1ace0b2c641441d8d6a017c360864b123e054c20e8cb117ad1076386825900be12cc495841d1921017e99185f900be330463e405f80be2fd4a3e870d0bf2096426b882984b2341226bcbd31812342468d8151275a20a4609405f97ea51f438682592646135c6048d031a12250426c805f1a3633e49d68cd71799250626b89271282333226bc5f92646135c65e85f897eb19fca0881528bf319fc34a934502a6249c5fa85f91865304e019804d04ae01f2259c3f726464c944b5415382a612cc25a8927198e4c7c6728c1319e610646714c1382a6304c386947d18de09646828ce29827054c4938cc70a1625062e793650cfd24be9918c7d1906104c63a492792820afc0818295124e4c8c4978c0d882e31f24a0c29502a619fc4a08c3717ea504449349418cfe4d144a0938297fb003c93c4be7882a31f24a0c2c10cfe4d146b38295264a250433f934508263482559c50b249e139447d49d5896212d425bd15f15662af20a9cbfd17ce275463d89d52646304c0a98c63181a0b1425a84b7185e45e462584311881318e12e825b04aa1c3463e8bc108620e3c63c4c1382a60c4c18c82fd03de12d40f08bfd02ea27f25fecc7b13ab329c4ea80f317fa010c6094c0d98fa10c46064c13a6e619fa5fecca702a64e0c163826117dd054e0a98ca7264a4e040a982c71a0a34824eacbfd182633720a9c2fd0d8207bc0a982f70b9e360434a867e82a731aca3e932305fa07bc25a81e1096e31ec0ba8c2f22f246840a98c4f189631045de843102aa27520a9cc6b28fa31ec61791a105fa07840f78175264612d41628c8318fa30340a9843113a930be61782c518c531ae33f8c93194e1a5463582c505722fd4619850b268d31ae17e8c930cfe329c34a8c2b057631ac2e78d818d6a1b042fd88890ca1330620d8c74994f329c64882c91855329e16282c718bd324e17e86c118f61ad432682fd0d8207bc11982f91509322e021812498f74d1433f4523896a12dc2914c13858e31aa5fec2bd05723242291c52307112f9e64182c5189d2f8e1a0834a97b34d541e04bc597c22f145ee8bcd886242ba505cd09194e2f8412b8d0492d712cc25a8927263e24ac6254967804210424b1c5b922a5054e0a88153179925661198c8b04be2f024abc5bf1825255601e943a92a3020c015494b8c9a28624a0cd530582333a49cc45108be282a497ccd3057e320a495cd53059631f2493c91f18be30ac1608c32923f2ff466e82bf1921246e1938619079a194429291e7219a05dc82590be922b0ad417d449989324b2a486d01918f5241e3089386920b3c1c1658e9a9207240c22e845f13b5240e4eb8461157923fe875928890cb118422f8ba2828721940a184488bf3142c32385f891fb42d434148f982fa19541a048f5a9020bea479ce1f1c960b0471c48ef8596) (ReplayFast.packedGroup 6 0x286c5114ba988aa2ea2820d01d1d961094820403f807600fa857c039007a38424f8c6b90d5e192a1cdc4e507350c264f88308a127406ca1f8f2ea117297429f8a5ea0ff421407f88fea0fb004c89b5075a9ea50fc63e506d95fa04c44f24f69a80200dc7114e8d9f2e0afc7464caf902241b4657491b86b2246a48ac13d1229216622988588ac71b2c2b14cff8d9a22d242fc1fd10bd0c463648310831f08340c74c838846320a5dac5031add199642086648baf175c7b440d583fe4372033c06701a9231633688c48d8b08cc362493d83f624f233ec6cb0cf9223601a8cfe90ef0da4446485f895621da188c311176913562b0885e87ff13541ff4093843e024a832c6d12355417e1b4915aa0b7188c9c85059841a525a4aac51312a9415e5668a8f046a2c4a824cb4d0bd22d3a75bc01121fd31f680d8c7d1d6d3a967528e9f082e3f7281fce77057e3d4281bd3ab1699360620f8d80a06b4eec5a64ea58826108475249f1a16627c2817d02114022bcc18c8a96a043408418a831313ad40864f4831f14ed39d673a822305e53d3e810902f062e3d3c553502f951e0c6c5a6502194e63d3c575501f9e9e28e418d8a52a0330ee41dd84e32027006486645d98bb24e848624feba25e122a3add3d10eb530ce4bd801718653ec65519369151d03ee07d81f49f5703ac918909693e327e418389f08eeb00840cc87749f1b3e349b48a9b14fa2a1c54e876714e13e365408abf14ee2af43b38a8a9f071b242f58632998f08144fc434d8c0e0d325e2d14f198e45ac5e24f7f905a279a7bdc9f7234627927b5c61729ed187e30f85c29ed30cf41584f6781320eea2a9c55301113d7e19e894a9eaf0bf49b44f558b92493a7a7c31306422bda7a5d0eb1b313ceea3289611f0a095c7984d678d72359a795c2211e56096c12a8bbe9e5708845e5825718d93c1e8778dd89dfb3c3c7fb82651bb93bb613082551b713bae966840d1a6d1b1611086c49dcf0d6430c823d1a8222cc34585f50672334a2a5c6e30b6619042a548ff91fe42aa772cf5d04be3762771c68309413b7e0cd84848137078c04d82a09837103441d4be998362fc22a0c4fb17d2150255ad469169128de51b8a9693bb2ad44ee8459157d18ae11a8ce88a8b15143158a858082387a01fc03f1c11047e08f8a8506260c6c5024a85950a2bda76ecf5d1e1609647f14edb84ba098c7704a85864a0c844f148c39186387a203c129214e2a3c90289d2824f101c0934063950a018a769c067027e0e22767cee51b493b1e26c91809d87067401580ef02e93b0657f936915d5276e55f9165153927364e689d1062e276a74dcf3104ce369a741caa322ca2a3a031c06315ee0c8495e4e7d93a62a8c5538d5b151d39d630e82f69ce718748fd4e3983d607740ba4e2f8306459a6e5c57902e536d630e82fa9b6710fc2e14a3793a21164549466f8ce619bc44149df8da218e24e1ca37138604544ef4db18a0a14249f68f409b0331f4769483d8bde20f26bdc185165d1ace35f86b30c99359e2b685209ac319bc1a04d478d72351a6a9c7610c95351e2b6861c9a6f19d49c44d21832a07d407b83409a37017c1c44d09928244b2681d2fb210933e6649812699e700840634ce7979a092a672c6b9067a0bea649c68d1925120e241840899c71ae419e82f699bb018412842c39e2e3bf41618e6099a71b742a84ccf8d8a0942666c2eb0b85050e85a8142998f2f14212914e8c3f469430f8088988331045b84c159f820afc75d4a3f947e30549e18f3483e707cc22f845516bd21d610488750d422872661c3e522f133061028972997b0f0c1fa4cb786b621448734ca78c5a40fa64fc941193320b48964c938d26170a648c20d038132167f084251ffd320e212901a98fb108421190248c3b188430e80888913066c2444c7b8dba09ec011863f12d6005a63cc56b0b8531d6a5b901e98df18fc32285c293fb08344fe4c6b9e4618a478f491f92da04020a5c91f037206cc0a5462b80761512002c62b09f20012634c52d28b5194e32990b70939052e0a581f498cf08343fb4c6381e630aa4bdc76105b9151627d8544887305bc0b381f4886f212c0fa41cb8fbe1f6c3e487d1086e10e435081cb08d925be4bd8971022a25ba4bdc10f022625ea62fd12117a9313e0f281eb02010b6616c8696989706748494c41860a2c5a61ec5030a0e3b62076c0ed089130de01c80ea98671b0c35b864c985f026404b892a9857174c1594c298ad60f0223fc47f03cd306642684888a970d5c2a585c2982b28fc16582bf1f99303615f82c51f6130260cc819500552fd6326861305652fbe1ac813d03e9246e19386190dba53dc326854f0aaa005c16e859712352f9e03b8201063e480c4314be18dc212342654bdda7320c849cd4bd7842a04fc0ba4bd390f20a2a5e6c06500c207d2091c02102452f167618ed2978319749414bbd877a0eec2b58486955f185c3284a6f871a1132031ca8514de2bdc1858a7080bf017c0314a0b80be495a428c05f10a1220602f8880847b017c11e496d80be25b24fec05f298d279e02f8c1493ab017c953496b80be53724acc05f24c5255e02f94269297017c6bd418f80be063a4a0c05f2989172602f85c88aa3017c2a8492f80be4ac2495c05f2115147e02f851e924f017c885465380be194a2e9c05f0ba5))) (q (q (ReplayFast.packedGroup 6 0x3fcca5c49bf9bc60b2c6c749bd928210224ddc9bd1376114c4df50159dfe0af47914eb59f5e3c2c1608fe6962334dc2514995a5123ad2186c30d132a2c42803d04b00c526f622e84511379148e2918af69f933f7c6828f0e9e8b3bd47a282571b89172e2e586b48887110c64c4fbd9da60e4a7d8c13f251253241284fa38d2a129a7c2caa308a22a827bec1dd233129d653a8af708ae29da7bdcc7119853dbe09e90869c9339246c14f6d84aa36da724ce4904ca387a7b1cf6104ae3c3277ecf0f287e3f7a771d14303e936e67718e9f08463f9a298c531285d096e12d8efd1b7137e62ce8f6c84b7097412d8df89dfb099c12d8f849d6737747b18ff71c8a3f7c12f93969d373bf474d82631d653db6062828a9ea74a940f590e70c420be2661ccc307253bce03b89b09ddb0e4c1f283889dcf187417a4ee3883e10847574ec58a16156239ad2890e6904760df811c9d6f01dc100919e9d6b4e542264eb384c237e2758c409107539ee8bc83929cf30e0c1fa4e4d830645a24f7d0031e2a0b2c1608ead0c023eda4f0cc7103dd273e36e9130932b26544e7430d93de0c344f1830713c10c3618f830d15c114c677685309763414c1c9496f8b064d024b2d4591e2d19de2aa867691832f348f14735a0a64e54a4e46778c8618f433b4727a30a3c5a343c10f1299172e2e58689111119de16e85c91111051e073824b21d609340a394c88ce3160c8d845319182369a203c0fb05690dbe15990b529dd0db69ff836127e62ec2051c0a306b20ca2107c20f1d6909061b68ef3057e0b2c7cc40a3865e0e3405192890651028e06d838d11320e4405188b3065218646a085f504823b9c14942418c3214c2107cf1b057e3ef2051c687043a036c83e854928720e3475b83910146009420383e907de19c4149827b06de19dc1438241041e104c7328ec5105239e2107d45d1d663ac41078e768483108420b8f19200e39347b690151f46015c12c82408cef123c1a18476880f036c83e94390d0e15240518025072224e40f988c70a920bf41f58293143625940f7857b050e02d4811945d082e3c6412c8f6c8147036c83e86870a921914a1c82fd00d6028c1f483e307de101c96584cb1d9207dc512896f1396218c36c8781239621ec39181d102be2822203c0db1d6e0e441f4867120fa50e4a78821d06de036c1f7829307d20ca430c907d07220bf4035848f06864d3c23b828705f6101c7b7943f1f9609647a944778c8a172433b40a381b641f4a1c86870a9219141c88735014611dc2da828f0b9217fc26c91e7203511de06d907d28723b2410e8645065218641c68eb705260fd483d83d3077e42dc39381131ef5028e34380db20fa152439a943929e219141948619071a3adc1c882fd08ee16d4147865301464d3c3938fb11f9609647b78e7b08363df223bc29307ea41ec1e9847718dd1cd606d907d287253c432283291d6e01ac1f583df05261cd48498ec9057e0f144e692cd269e3f2239ac5dd05fa32f44b282890e6a3b8c1a547358686124c8c0812920ea1cd444f920f12e64d844fd473596de2d545b38b73134a280459884af01624aac100835103161cd283ac8c726d20d7472e8785142e25dc80ec71b21d1259610e86450b9231bc7af896512e30d2c69b84a092cb0d0c4b246878652186406d907d28720e4417e90f30d0e192c36389709b034b34892497181b60a4c1c6907d00d620ec60d840b1a6e25c41fa907b12ba24e451f907492e30f7c4b8834b092631f66c08c7c92e3306c51f8971234a46740588b069edf3dbc78d8259203914c627a8530a0db43b417d4f5984b23a0415f8f589ef7283c7bd8a148e4f41b43934a27a86a50c250fc45108be287a505cbad08aa289a0ddc043037606d4505419b83363d9a8d5c45f13f514c629882dca067045408989c68cef19dc637501b9272235480d841b2065469e0f5828aa33b46948ce883701622bb24b8c991132e25c49b451a5a33a472c579919315e946764c88837132d11664ba89b108b226ba8c8c2e5067607d28c4cf231e36105478c472793262bac4f28afd15fe1c9c539493992722e1c22a8a0e92ab3ad47b789552039408e0f78421082639e4a368e64a037406c81181eea30306f40db81f49a8f1afc6a3517f856a4f6c4a540fb81ee03ea35bc6c30d6e19428bbc6e50dc217ea66fc6e519bd45d619783290dca45ae30c864a939f273c17f89d09df704348b34ef39de63bea7daceab1e260afc7da4995863253e24b8c99712e211644ca4531849214c289bc4fd244e08b2887d10f226d457e2e08c44a2bb15a41dc515b89d60ee28a7ca7126d229da8a1c47f1efd44de4f2831f15d544c655781eea24b44cc1a5467186520d641f1867121e527be18c8313060227ba051d1e709b2139405186c4a243005c250511d8a2e11c4010821d0781443e18c831313f131e62ff8c29a7b617222b4c56918f1273661490e10aa12576238840a863b257427e930a823f047c4e6831d06464f6218ec31d1535442e6698328a1ff1a2c4f850f78aa2333a56bcad708b22b620f0c45503c143d6a278aa29b871c8c6e150f3a6261b9432789f10aa20ca2616c2cb185942be02090aea1a31b943254671a7d60ef41dd867118dd430637283f4a1674fac23b85c2975318848f34ac1a11e359495b429f95820aa414f4a1b9752) (ReplayFast.packedGroup 6 0xcc4004419f8d2a30a47e284a481e30f9c1f683f1010e084c064828d01b203c49e281e70716084c043828d01e24f141f980c903ce19243238641250a0bf441e80ef02ca24bc83581f500220054016932502f6153c2aa90770a660fcc33c834505ba067c2cf84670ab63cfc6d48837202e22e482b90911e8d20f610983f302e6176609c906b1075079e17e91b503ce4b4c97387f7125e1764016944717b219e46d8946083cf46d41c982fd107a059485f81f528964fe49f38bd921fe1b740f3483d872605cc8888d1b0272019c27184e509d2149c64c902d077233e47e240f1810e084c14683f3065604f45f7817301e242fc9ad8915072614cc1cd91e306564d6c17e8d8d11ea180c41e5325894e240241ec3f3264a3cfc41b8b4d107a291a48ac13d21d60e24272852b258e0cec48a535ba10a176447f502d82ca40b29abc6930dcd45668ac89dea68f098c1308de889030f4c04c848103cd482e04894ce9b63210ca2692331b3524164828fd71e820afc76c417b9b6205ea754c39b249d257e7f0895f1d51453e04c83bc890312041df506b99324f6c684415389b2054a816c0450d0933361438ccc9f8b0d2c1598d369b533cfc8e48b4320ae48ac566496f9b5247245168a6912de2a627c5c2551ee511e623c8f669e7f296c5c78b49268e2b6279bcaa71d06482c5514bd9962236eca3040fd81fa026423e8bd89ba33cdc7b248f7a59a23da27cc4f91e7a13fc79f44f989fa13e427b8f409b4737446d14a7594ea453a6f7caf5106e2c326e8cdd1058237ba6d4ca3314da2a5c9a38aba80f336a471e906b01421c2c38080791f8a3c94160902c882342d469b8d6108213cde79b82551f154d5609e8172a68f160c9995345a94618ca33dc5a30cf533064638cc0a647231c991820113494cee5db8f670fed4cde53891c914ed06d6a258bfd036a017a992cafd1d81029e05393a308212bf657e8af6a647231c6608a00a63f02140154143a512050a8b4d1691c55490632d8b6699830824660496792ce0efa615d241185540161b283672009380667e89c496232c441a54dd59fce0b047d74da99b5238041608dd4a62b12a425684af17394c2e8f38e7325b9223e041888e820304040ec81749ccb104c73253018a9a14bc1c948238d92208a957d2af15e5313e1458c4f17a53fae1c881768d4313f43504ca79e2234147f041978d5e329a093c197024d22c63728aae8e0b22641f988b08d43097c38242718d4209c27afc84d1fd521861b388609acf1afc6b3482388b6208a653c6bb1ebd306617e8ca693e7306426e912e84ef023c64a89f304ed4bf60fd9510a5f74da44f452f383be346a975c09b05ed3cb620f8f2c888b11140fa52bda90a0cb268dd11107264b4c68d440f81fe102420790ab050a20b2958c38320f5063e0c7829292a302144a846c38d621b0a957c20913213d2e7a58392a54f0fd4952c38b07b94a8e2ce83f4a53b08249df4ddb9bc6376420c8ddaa5330e4c1f18388a4ff21e41494fbd9f7a05e293cc0fb055d49ae87391790515370e36c836110de1e040e88dc2a4c70a1417d525988ba114c5c34afd95fe115c57e4529a0a641ec2944c19a642064c60c40ed81ea03b230ec61d0655495e19d834aa4ab4bf42729300a48f06e40d9805aa4870b9c19e85c2a4830d5c157523b86960d5c91d523f9d720afc7df523b83ea0cfc2e152399bda0b046e745218a424a1247ec8fd0561489e2728388a4432cec3b38b9299e71ac488a4125a17e24bc67981249b6725046d9461d8c3a23d260cd12f2642139460c4db784ca09646db4f9186ea3522702ce0504ae3e4290bc26504b2370273dc3e31cf514a6875824b0a5201841ee5215906e29c2061c0bf0185482e22b8aa091eb23d419548c5918a0aba259c45f0965048e00881229dff373c7a882571dfd46ee6db82591bd136ce89d84731b6646ea150c2a105f548163349502a37725048975199a3324ffa81cd2e7210a0caa225c13f08961ac48dd5025a10a2862480d507120240942099038a40714fc2d45201832612128ebcf231bda095c7bb51bb8d721afc30f51b58cd6092a8d8c2092435469607e946ea33b36bc79f825f1de146668da85a8a30b036c14951698c52389a361c6b90d7e1b0c30f51439afe099c7134ee38292188c77192b69d673acc2b94e7389b2138c2728d151ce544c654082ff152d4496426848a980b2b146028af6977b07d468480971779100e935840301112c9e5938af715e60c2c5724c418cc611ba593cc4105fe0c5c59350f381e6252a849c4e325e5418e8319094a11b44b461c5075a302129a803cd93084a37f2776c98526d2262a642cc851d513ace8468372813707ac04d4e7da846117c22e8a12939f2d345a4846313f11ade7f18dd904ca3c2a073c0e70b72096e1c9828f21d5039e073825b0b721b8c0bb910d0ca2185c30a86b7139d096e12d80e70dc616e4a6d89eda2321544186425b81ce1b8c2dc86510c2e185435b828f0b423acc6cc825b221a05dc4e7c3931dda017c10690be84b70fbc37185b90ca2185c1f98a3707260f944e7837513ba20dc367898b14da2aac4a793dd23fd039e1f790750b72039c803817707d6096c58f91eb0c4242fc776425ba54a2c7a073d075051e16e44f680e71432096c1f58e7ca0eb16e46cc83eb28c1408e44a830ca037)) (q (ReplayFast.packedGroup 6 0x346a698c4f7225533461068009113202140418167230221fa540c009113207ac8f680c1017a3cb498f491f86860834004889925e60214041816710fe46041448c6f08e611da323cd3129e107c6106817502ee00ac32781eb29b653fc1a481f11a2e44d20efc31305fe2a02015c02b0c8e3faa02dc30723922b92015c05b29c605dc2bc80090526083401594ff0686077c93c864129ca155444c90ed234e1aec27a85db0272002444c895d20590e3e2ce91a680b700ac10694ff2342016c35981f18012334202dc00911320214041884b041a059c65f81f48057002401580c5052500ae10681e503e247b402d8009113202141a194ff1c72388c01581eb071e5274324854f0aaa031c14486c1109a247a711c0bd0525375e69882c505723a4c2098e949a8f237c55c4c97a12e024464b474780122264277874697eb413c5fa4bcb9db63b72401c22118da2f2c5e38802888b11142e14cdb80120cba66cd1691c451f2e01c8bd48e9f158484e9094863b00e412c831c8e7b10bc20641ed8d721ac436281ec8d5b1ac41738c2a88b7434c832430b8db20d3c18586090d5a218a0f4d11929b643da074c5031d4900ce04d8d4705f1005600a8f5b1e1200cc12b825901d2375a019cf091a0a3f0a00ac0151bae00cc7204015802a03a61c88fd4806700547fe8fd4802b3f5c00a8f9904f639047848039006502363a7931680673c2427e93170eae1e4c1b98fc2802b07a42d08015230a375a00ac1e9202e3f547848cdb19b2390481190a10e761bac132803309fa086c1b38511009e03a4912906b260a2f0c06680cb0da21604303845b0262023440987f12572157439c8657002902363e581d7011a10ea0f4d0171faa3c2439e8dd703d2408a39ed0171faa3c2474e8fb904c613f48f3850f1c824d2c39e86ef0a8618bc7e64e9d9d3a405c7ea8fd71f8e39020f4c4fd04ca07a48504fc79e123e642b080a3252a09946eb4e9d9e12405c7ea84fd029a00248758fc720d6375c8f392dd0a5a412c74e8fd7052600f42d08f990ac23acc7e1506b89fa09940278212a09705b48fd5023a1d63f1a80bce4123d2375c7fed0171e123f5c7fe87570f264d0c7e15017a5da3c247eb8503202e023c7cc5017819222347e14ffd84f64c5c7cc4ff586564adc7f7d0c521553f165e694c29f7b19748cb4f7187a20e4a333c6670ad93d9607382929e7f4acc5af40d181a2544c9914f2d82324d32463c8c706c13c665798ae9255e2bc46958aee9e0b0a3c8f14eb1a74e3ac2752c04d04ae084a16cc4e309b6494416c491f937a247a659c03919664d2a732cc95246235ba6e8c04302e936fe7b28ffd1ba136c689689009b530024197916b0651350600483289a6334c42108e649a633c6420b8e6299f342d49669292998f163450c4ca7830a46b262fc7e103a246f2619c20308b6181c1918d3098534c6c0904bd9a7a20bd42e78088979f443c54789d3062a29ca13cc56104f12ea67f0943f1e2125b6811811e807f42bc01f462586324ad2293d41f127d146e28d8b490406283a28dc20b198d145e7f08fef08263fd21edc82d0a2d0aae24792c4846f170c173896c81f344b489780f902e9084e01992f480b3016406341ed85d6093205bc0b713d2080c579415385823d42078c52707b502de102820b13c5021e5bf922915b101ee30b8d4080f310fc29585d10c49007603d85468013036c00e83f3042607b403c82ab003a002403c81a10192002c5e78bc70a362fa203cc08701e200761f3801d07e6054c004828d0692460c444864318510076043800902a60e2c1f683f107ce084c1a180b7117e4f1411b9059023606cc94580d903ea176400e819d011601e44b7caff23922baa03cc14d019201e22eccf851d0508de45f8009051a054c10983f3037e05dc8f681730c92176205bc00906920a340a9821307e608dc37391ef20b2046c08c81b3016e1fdc835890082a7036c0a948bd82ca25ba0a9c15304260f9c45e8fbd07261364272852b005922f65ec8153042605cc0049059027647b4a7283e707264bcc828944b09ca324c64c8d171075054e0048ba907ce084c45e90d720963ef42728153225e2fae031901a975305dc45ec009175222f25ecc0091753059410980d912df06cc0fa48bd8426470241ec83d1179239e682923889a73a9426942f385e62ea48fd45238a1a354a208c5231e7500562818b032759002606d83f3042600540f6800901e20aae0bc819f8c8e054c86440f18016001c064817b083e08845f588031919002606d8213002a07b40bc82fd01920fc41f68bc7179e0884119800928c1005606d801481030ed41ee402d8c9e53dc2ff401581e20fc41f683e711ce084c0bc813d1efa435c1f98bd90a9e15541f982131efa435c0bc813d010204e40bb892f17b20a340168015298614cc4b78dbf082218f4321819f18520aac444855b1e7e19e48e4909120ae3dc2208c21302ee3df41f98179027224bc146813d002a435c8868411072a36a2208c6b3108a15b4619834b094e10444804bd98736018c9278c992035239e1f383ed07e203c40408f7d042605e409e90d7221a05dc49790871f7a0e4c0088d9909c6139429583bd1932239c24f8ca700c6193ca7b8d16922b3c143cf826504be4df48ce483d9e5a46220f3d0ab258e0e22004cd9b108651342b08c5f2466) (q (ReplayFast.packedGroup 6 0x38ca673cf3d04ba3bba66ace2704ba3862668ce0b1c12096470a4005800a3cb2667c0051f8510e600284388177001405d4445800a11123a3c0050e8d33360028cd0985f00146174cc5800a491a0f4c00503d132fe0028fc4846f001411b4ca5800a46421edc00507b522f600288bc994300146664c9f800a4cea0dac005036932660029242814f00140534c93800a3b8a646c0051b6532260029074889700142254125800a0492643c00521e526f600289bc977b00145de4443800a110a23bc00508ed19de002867698f300146844407800a101a0ddc005037503ee00280fa98df00148c04c6d800a3262633c00522fd15a6002856898cb00148594c5d800a457262ac00521ed311e0028f7e8c3f001430f4c31800a3b0a612c0051925052e002814a983f00146674c01800a31ba5ffc00519cd2fde0028c6692f700144bd4bcd800a2f3202fc00500bd2146002885091030014440423d800a08f24fec00513f9279e00289e692b300144ac4957800a255a4a5c0051295250600289408b9300142e44bf1800a34ca497c005125d1fde00287f692570014495451f800a147a493c005124d174e00285d2905b001441644ef800a13ba386c0050e191b0600286c085bb001416e46b5800a1ad233fc0050cfd03be00280ee8b8700142e141f5800a07d25f4c28728852f960028c9e979321ec54f41ff83fe4a5c86d91b8978f44b400293db128117f615c82c51d31049e01092510bfa049c1e04bbf858e22ea5dcc01120e1246e0218750921b002444c891a900727e403b8a8e8ffb05ac19747f997222c749108afe8e8b07ec0fe89f90012267221bc005041a10da398c1a1021e40cc4f2472d9a1e23a22fcc00518f1150e20f842111750d6e00284770bf50d667798aa285b714045e48810854700147aa422f850e478a110c5130e89032639887c4803b164c951400b9d1e503c70040078a1200ec11687410e7e2004387873b20e6071465082da800b001c00e8c1f000e001400e8be5178e321c005803b1eb6315462e870b19aa243467582b9045e1cec3a0873f20e61c3c4008d71198a07146508c94803b002c00e803b0192036c65f85a1044232243808c64844320a411040c9800a002c1108829177d007600e800517e21c2c5dc401d803a31b4003890d19190076003890d003a002400584fb197e168406487fd0ff21d0c40088931912425463240c98b420884289800b09f60d642a1862700c500761ac830c800b002c01a800704420d645e3801d188e2fa45fb8c1f184a2ffc16080050bf250f41518c00803b0d6c00480c90016001c5e3872d100600721adc00b000e2f1c396806b06b6200e110825f0a2601341ac8c3105462152350c513009a1a82396c221009a00d41b28c8704ae200c066934b198a35c439d87410e7e023c8398d0f0e1e200405281090e59200e1108257038a331200ec06b044224340058359003a4554401435b86b63d9200ec04d006a13ec289801c8e1705b405144d580124bb2003c0070b7213543858f2b191932860fd872c991b3414005472da12a4c5c98182db1ade1b2c8b6872d21851c2e1ad918489ab0d641948009197d001e005835906b64bbc5df80071e560ca40048c651912135414947018ac23aba003c00b17ee32841108bbf009a4dbc01d822106b22efc6328c8d17aa33d43858c6d0e0232940034ca181923282460d2f111813f0e28f86509f730fcc00489d89f33236c41d4f8b83fa3442641cc8318fa40f27adc00b0842001a796c2e919cd3c261c283929df71b5c0c18efa8507160c14148b78da222da76dc2d505a60bf49364ed9811e14041b28561034a068c01790911d5e205c44686cb0f16032c83993170b0616b440981d701c2012c6874e9d8b9e4d92159d4ef210a0aca631cc5d18c534862809096994b00d4652435786ae3482221c1db0885172e85185ca8d5b1b8474e41c78d7e1ab2030c061038d02fe05f94ae9daf06641a04cc1a6461af625c8cc0832f1af40cb436986d2401275ec20b09722724004929c86db46341b6440f86b2103a759d3d125d53abe2808eb282bb0c640ae4e7389d239ca221c1eb0885172e2e591069d3b19a4a034e95840a117c86e4c5f98be4ab2749d1a507893a3e0fc81fb03fa25ca43fc20d10fd39be069910311a10346104920901a1385e7c58f1e972f385c36c86cf172d385e5a586cb169d365e1659028987b4464a6d856c917722ec61e8ed6917739bc75e8d05117609941318d971d5e385c720c91f0145385e75e8e8f1db2140470b83730f1641cc7204e8f9d7a010473748bb917639ba26ac5a109a922ee76c8e8f0ac23a547498d970b4222ea74ace951d26365c1328e6e9d2739bc75e83911dae168402084fd1db23a4c7594e958b723b5a61ecc3d1db216e47478e17011e39bc28183911b2e0a4c064888d1d7930f67478ed904f60e446cb8e6f1c2e30f498b87570f26205c75e4e938ac23a3a720c27b262e3a3a47ec2b90029231685a88fd0d062312227d3b926120f7435c844e9c4707ac17b8cdc915745e417a478d8f161e543c690610e0e22aa333c5970ccd1d1612f874525350a9633082a524c9346e23380fe9503050c206491f80120a4a015c34903e20834a7f8d17005644d49bd94e2805707c40048293197e00ac1a4821d1a2e0d0c10694ff193637e448f8a8119a2) (ReplayFast.packedGroup 6 0x1e8608e904f26a221a400885cf0f7644bc31187cd13720fa43d049b9823a413c9a888690f76173c89792e90f9a05248a58295044a040c2ee86a5095e073c0e4869f09522dfc58383eb07da0eac5d089b916f6005c5aa8ba5124651fc0b8878102361d9450b831505a12dee25484af160e2dfc35481cf0392074c34f8ba3279e2d5450b831710c6046c3c281710e5e44123e6c11d209e173c9a887bb28e644ba3ddc4ab095a12a496687bb07a20f8c3e64869a6a20d0c3a847cda56e2e9a3ddc4af095612b48428b9a8f5306e40fa47a1877a45dc2b4479d8006534a1c0c39d012a00ec5f641878d16300204acd07073a025461d81870f3a1e841ef8d0d034200dc25584a91716105c680838108e233ea3d0c79d012a061c61d84af095607240ea869f09522e7c3d489b916fe124c3798a1716aa51fc3c2871b0f42034a3d4c09509521e742578c3b0012036c50b8bd10f430544683479d812a061c25784ab07c60fa42908b7c830f30ec257879d07c60fa40c38a568f3b12bc254879d14c2061e08a81868f3b04741ef8fa31a1918be25784ad07d20f8c5bd4521891e064c220c2110381100634a811c87030e7c1bcd081195505c625784a907d20f7c5304095873a05c404a838d17a211043ce40958e761e5c04a8cfb07a2061c3dd9073197634341bc93031a310de608e833126a2332c14e829b08021a5488e8d00830f12bc2548b0707d22bea0b8ccf706f205c43d08743070234620b8c18702e10e060b8811d0b7231cc281934b04c2095c6708c9d0a4a43221bccd1306f21e843a18d19070211045e843819a260de43d0874309ee31cc01c838126963274131932b19c111068508c72812b025465d439d980e0e743d48bf3231630721cecc1d182e11043e68797073a104c608439d8f522fcc08e85cd257e303c1ce8c22888321a46108521181604743d48bf3029a305c25784ad0952119420986270c5e3044601923d25d211040b584750bf607d4246849107b22dfa434c5210716302a290c14d10d22eec5ef87cd0dd60de42904bdf8f522fcc0a68869177605b46018c1706ea04740048899095a12a423284130c5e3044610923d0b9a142c94292bf1acd21a660b811d006a061c3d087070ec6104c6088bf904c20994601886918411ea66038421182d05c61c88bd0823b04740b84521872230820b8cc07023a312c0b84505895612b42548b87175a12445d3411d823a34646af841f02e104760b884af095a14141c8838b0f52341c5e88cf7009e0dec3cd87a7260e33ec211841529b230ec6808d0d264244ec1e184eb09ba13cc95d852102391ea6282838b02e21ea420f8d288f5300ec4d7878b0dd605c42828391030e107c5ef450582e214146ac479d8716344a282c50502e212bc25684a91a0e18a43ce8423082a30ec6808d0d18ae33ec98387a90f9e11940a6918a98af0f44a6c92bf0786456a3cec1710a0a33dc6838629095a12a41bc879d0f9e1194211814d2152036c61d8d0d184f06ec89c4bed97da26ba282cc5702e214141d284af095612a420f8c271a7611c41e18b7d07c62e2a62bc1710832107c6a24c4b883e305a613c41f1aa92fb684f837897af1b9447241719af205c464749af8a020dca0b8c1711a3e26bc69a92d7030d26be68f81711a0a09941c58d74830f12bc256818682e32fb406d81711a3e309c2818d6d07860e9469f417197da05c41c88d7482e32fb46138d1f03aa1a7c2568ddf275a315c12c8263196a33c402e817111761dbc15f91cb002a26bc87281428703144425784ad04b2015c1168cd7070122963d787d1079e1a8c236476f895e2d0c25483e316910a6614c86570edd112e32e940c88130e4422581a105fa511c5e588c30812022c6b4440985fa102444c8747810a020c2c68c4a8897112c30dc2fd1e4e2294184444b852610261f68009221d101665882870d81063e67a85fa81f30fa41068343031e0aac24781930d621abc37283e32826121c86280f9012e0ef427184050232046c3a384e111e910160c78193091e324207cc18f0326123c15586af090e1b941f7820d03ea2fbc5fb813b065603e4272839b13fa4a620c7c20d081204fc0c78c6f03ea132c0d991110d6229ba0c7cbd70812002444c84dd031e13ac225418f841a0794204813f0c36113402f800907de22640c78409080a0fbc00494e5010a49fa5ebc409041a2f5c0df913b19e6132a5ebc409027e0d0ca728bd7010629bc1c68c690c2e3fd270cc9571075385e10680090232046c713440980120fbc10684092996385c08c811b1c32389e93f88bc9c330fa498d840929963d3c5ed85fb1ffd385e00488991ba2020c042887e9ba3470ca71488f801e00644474409a6360fbc0df8dd100120fa444c8e1718de451c14982851bf202f414483bb183620ec7cc8409137a15b426e86e50c39385e10681eb12ae4c6c1f781bf1ba220ea70ac86327ba3522700c2072919375e0df92ca9ba300ac2fd435b843a0d6a606c4d30c8e375c15c8c0d1d2d36ce09f8a6f21ad35c609f820d086e374486b4d338b8619a462e4d098daa35447c54cf59d521b7c1514b038d16170a477c503160608b2161c2c311de22ec675c2bf002923be16088ee99ab140c66a433783060cda66ac4ff1e2d230e66a88c297973b745e58e1699cf339c12a82631f1d335666a825504c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e2093c5cf068a0ad401082b1218a1a54a8293510d221a2c1128551046e0b64222812707be0efa222c3c51e9e134a07dc0dd01b203ea093c6950d22173c15a9505024d10fe36290cc824f00841e089cd09b6049a063c23705120a4c2c880c688374174a58440187e6226419c43db80be512a14cc27b004613d200bc01705310f6600b8ed88617005c18543d7802e19ea1e8c01722110eb600b90788757005c38f43a7802e4b621d2c0170fdd075e00b81d6873f005c37d439d802e1fc21c3c0170fd90e163488b0287031a54876437b8d6a0a8a16fc04d0a261e320e7d1a11b9507265e6825082e304f421b411d9ffe3c441608fb2817731f46418ec8812b142c2e48088802f025400b82df023a05c40e480bb098e073c00b8095189210846a242df85be106c62642df882602520e7c3c308e22edc1ed41c99aaa005c04a842118a105c60b88d3b073a02541cf87970f1600ec4d78d5e82e302542108380817712ac254838505be0dec24883c30176025435284af039e072434f84a907be05c45d28923287e0e042108c808703005c04a839d1886316428083a486f70b7c05d8fa302390b7e16f837b07ca21a21bdc3eb05bf0b7c00483e70176005c25784a914c2285c0878c5085bf02ec25684a905be0fd45c38a5b171e1dbc1c18d6b0d5634b41c0933285bf12bc25483c5074e2e845aa82df1ad612bc2548ba5017629841ce809500761a9484885610ee60d1459f42df895e12a405d8a61023a1774352869f2662477a05dc2df07be02ea0eac56104ed02ee16f80170d5612ac0e481d50d3e12b4254837b21da2e2c5c38193017626c43b783630f0a1e0c38d880707ca0e0c5c792730b590dee08e936705be0f940d08095073a04742ee86ab0d4a12b4254849506f62e1c5c78b9307060e1c69e867d09f60e921c3c39d012a00ec25784ad0a0226bc1d2878b1ad21e74691437b85be068400b839d012a00ec25784ad07a211c43dd8501135e1e2c3758d6900060dec61f841b1a490b7e25784a916fe005c16f83c318a202542108d5485bf12ac25484af173e0f644344017870e0b7c00b8103023a177435281cf03921a7c25483ab07ae0eb41f083d908021a0441988350e5e1e1c0d58363149d10060e7869f0952299c4e0893d16e50f6624983c4875b0eac00b83c509520b7c257838709260eb453043d787560e1c00b849107890eae08e83ab0b9a44bc1c382df002e12bc2548b7f08020f648db81e3087e173489786bf07ae113221fc1e5095e12a45bf811d07ba10fc348847e87b30b7c2548103023a177435281cf03921a7c5c9847d023a0eac2e6840105be12a42578b7f225e0e1c00b91dd0d7611141ec83dc888b04741d585cd225e0b7c25784a907062dfa200c2df080206fc25343d983d60f64a4e85fa87570e1c16f8017020604741d58445090e113c344848b03c612a42578b7f07061122227c103002e0b7c1c384450952121c2578b7f0756129c1c1844e890f12a408e85dd0d4a073c0e4869f261e48045c9847da3e6296a222c017078a0e1c2498171075b0e1c24882df020604742ee86a5095e073c0e4869f095206ac39788330d020f7c5d243ab823a177435281cf03921a7c25684a9170e0eb4282849307550eb625484ad023a177435281cf03921a7c9879201175a0eae8f98a62870f12ac25482df070b12bc5cf83df17150b7e25784ab07c60b7c1f48b7c85bf0f8c16f80f9042a040c08e85dd0d4a12bc0e781c90d3e0fa45f087cc85bf0fa400b84af09560f8c5be918b024217dca094017802e111408e917705be44fc09042df823a111400b91772589074e85f80f904a5005e23e84a909ae12bc0e98b2109562e7c5bf83ab075a254c247811d0d521a940e781c90d3e0e1c1c283eb090e16345838a6112462e941a28017167e2d54593829705be0db2243c4af09ae12a45bf847d091e0e140e98b2109562e7c1d589530206047450b862f002e2c1c5d28b55023a1774352948688fb12a426b84af03a62c842558b9f088a2dfc1d583ad12a6123c081811d090e173407a847d09de285c3178617110618ec021839289df4a14361850b072605a4277462f895212bc5d1811d0bba072434f88652855074e2479289091e135c3d090ab095212bc5bf83eb03a60a1c07841d3895e12a426b84ab173e047424787a121564214297847d08f6423c58386a90392074c34f8c0117464f3c50b816b00c21fda26bc48f023a12ac25483d109ae18bc97492b7164518be24784a9074e4a2458e44d787a20f541e9848f0206047425484d725d211ec23e80bf07620e9c4a389b90c5e185c35a863b00863dc24dcc4a9128e123c08e928512561b0c2858f708c5f12a45c8811d0bba072434f862f141d135e1e88445091e040c243c11d0bba12ac0e4869f0952111ca73844912221ae40f18487175e135c510448f895612b42549315170e0e9c5d34445888a0f8c1e184ad09522e1c22283d1023a4b54247462f9cfa50aa222c103023a4b54222862f091f539c8834445878618bc2d884791372131c262848f176e506c22249b9878621a625784a916fd123e08e83c30bba1a9425781cf03921a7c247848d0f9b295c8f98b848f771f3404a462f8c5e4c523d0c11d095a12a482787a107864b5462d80110f760f441f192b7170d1f366a684131abd1eee1de84db1d39) (ReplayFast.packedGroup 6 0xaf470e46a98d72338c64382f68d4b048485f80f31236209c92a81788aa74fa4092454d8a9a154a34fcdb9020d1a7663a94b71d76108c81540958b660252347c6e321811a260b2816b03e913b627692e120d2368233ec67d1ca200e478e467d8082389233dc4d909ca1854016403da80200f47b44591840e0d743c2871b21d21e24564458fa15e388401b8e6285e3164c2c7859120264faa08ec2f1023918be05b87388bef1b3ca6f88de8bbf286408345cb89ca13748668db48b471b2440d86808ae70c9c05140798d7e01e41ee45198b9e031c2ff45158096075a27ec083010a3022259c871061912560908a25000d107675e88f1149d0e8e090800686fb17ec9da88ba85e30bf42238e5684a348b48be4107820e377412883911fed09467ce82511c8a3fe42b08f0f00723abc7ef42519e1e13f47228f9d011e00e47fc85a31f92096429b8fdf1dfa0d944d78d690f161e548398c450e224c0c98b829d0cc21f2c37e875d066d08be37281e8820f3fe47878fdf1f92095c77e8e45005e26bc3c788010f2a1c443c586eb20e608bc7fb8f0f0a06086c1c58fe9009e041c128837d09a2146428a89190ae61eac3658809074e4c0c7ce4251a4564c5c7ce41078f2e0d94017855f012203ac6908d73260e32ac1d186e9019a16043d58107031249d4409422f8a6601ac74d8fc8816f181432b85df0d920e1c40c406580ca530c0a08149016e094411785cb0af20e6c846425180ca3c1205bc0651e0a08bc03285790a4a094417880b90a4a0194128814923c615e42e5800725be17dc09480b7083a0784087849514722bcc57a86d721da0d0c26187db0fa24fdc2498ec0892b4da453b8b0d17ce0a344cb441d93d212cc24a422f80ca530c032822f0a1601943178643083918be1788525044602542b4809b0b960e4402245cb80ca478c14385f70af218bc2e58ba88c5f01948f1857904f617dc77e8727287e3e6c7f290fb1c8517de292806504a20bb48f18579050e063c161806523c60a1c0c7852504a20bb49168579231604720c7c525044619dc0c7458d83661ea2295c7d51ece0eeca3a94eb03e9101e65284068a3b170c19e894a8a1343ac6dd4505a2160cba223c2c711f90f2628f885107250a6e1c5844681bf082473740559aae4252028c5031965001e74f8ead1c1e001c14d803b01be3aac6c7838d1d4226bc3ca87110f161bac83985110a0230d4730882907920df4001805100aa35a405081fb01a61c4c1cf818326063a1a1e4ce8724564c5a14dcd8f05360e34750429b812200ec28089af1ad21e2c3ca87970e22533c98380eb030a0f2469c40df8722363c003ce611d3e341413280071d5500d69e48e74800f3a7c0038e870a0a3ab2003ce9f0a1214cc01a83651c1e3a1c756808f000e26bca1f888d0f1601bc8398d0f2606037c198829b269e3a42282d43f1cc222ec28382c3187232142828d651d4514162f88c391a3622e227ac603070d13c631f83850be617d427a44ef8c7a15a404a44ed807600d40208d7e89af135c15a89be89af367c88f8d8a895f423c1c4852b115512b630c830c89571a2434785c289530e0c062859d1925115e90691e086170c2c523845714b612ac9b4445787de12ba185c4af061629642568457095112be1858a59095a114c52e84ab095a0c2c52c86070c4e28bc84589df104a1e1c52384ab10c613c4257897e895712b4517831b14750c2e256830b14b6291c2558d5b138d0c2e1f78a4709ae12ac67e84ad0daa271c19183610f06201c3c287b712fe0f8c52b80b1085e221c4458a5d09da160495c91db267a3524700855f0a6a14e41ba8bc301224a243cd879914861e9c3f491290615135e25683f314ba00244e3862709de0fc452d937f0fbe207451784d7116d13be00489c7095a204c3f1937f07e2296a257c009138d12b652384ef095a271c2579369063e28ba277c4af285212b652f84ef14ba12bc52384ad10ae296227dd20721d113be27783e514ad13be1f9897f016212bc52386db14be28bc43789c709562964277845126d113be17e8307296a186452144af94b60fbc52f8a5b095e271c5238a2f063e0fc44bf807707c613b64bf8a5d0db221ec52b44af948e13b41f784af14b2297436c800912fe081c51785810476290c18393ff016a21ec3c0825f26e908ee193823b0722337a26bca5f064a168484586a70b02277c52b846307c6296a255ca470956297c30b84af296a0fbc17e883714b512ae52384d70daa00244bf820706c21e143f184ab14b6117496144ab87de12ac26bc321145d12ae26b921100d600244bf84ab09db0f8c52b44d787c600244bf8a5d05fa218c3c1880714ae419451744af94ba12b609f800912fe22fc1ba84ad21e2295a256c6d91a9213b43dc44ab840e02c443d90e91a4e1a743898a5f0f5e48d445f44a987de296a24ad2fb13c5123e0ec8ffa891749645c484511721097612e8ef0848b147412244878daa380223fd00b10223e9223ec3850bf5113e2da85c2888b388470882bf1c750be673384251e690b6614b8014858b0f5402c42b5858a2efa158c21517dd08967af9326824f437c3b8928f050503de06d839301ba03641f3805f263a07d2063c5cf068a0ad407b801b00420ac486290851b1a1a443458225024e1afca2082f9018e4144927823d033d031e06d80a3018e)) (q (ReplayFast.packedGroup 6 0xac20d4c6fd24c20a020cec84703a2464a0c6c1d1108d032606481a8822f1ebc7c8410b8656041a02cc009113206740418059086d005602d80f915e600543eb877902160d0c598811716ce06343794117a1764a3414a9011162d042e07c8b71002a1f444158af306922dcc2589122802b03e400a834916e5005607c810b002a0d0c598811716ce063624980f91691045e417869b16be0fdc973401581f22bcc00a805b041a2dc41a18b310ece494c58b410b81f22bcc2f88679002a016c10681c10de605f40c88b6708962a5c2368b31105e0fdc5af92e716e217ec18d8ffe802b03e402d820d15e60d245b985f1002a0704379818d03222d9c2258b310216045c1938b710b7e20cc3bd869b07ee2f1208bc2d915e5042e17e85fb064e045c58b401581f20d2457982fd00b600542fd8343064e2cc458b810b29c604e408b84931691042e0db8439002a50441a485fb06860c9c64d80f9152e2c5c5798b31052e083468b81c9046a511c08542359c5a38fc12c8e1c822f2d9ca768448821703e454b8327162e016c0d0800900560a3c1f28ad100b208d40458d691ea1005607c8af306922dcc2f8805b1176045c08581b705fa002410684b3064e2fbc5b880a909c2005415f854d04660d0c598865d053a16fc418882b0e9a437c1428a97134a24744908ad10dfa16242c3826904d609fc037853d04de45122a6cb7115e617c417e90ab11ea458430185a30963197425844e1868612cc1a480f9064e2dc47e78af316e617c417e8b31218a19742df8831103a40e48b08f3e896703e4579834916e617c402d8b1706862cc414b8015216a20ea258c34316610b6658b93e705b111269738d4316bd0bce02d820d0382416425881e5199905e6259811e827742ac194411b850a43aa08cd47307e903b601080ec81d3002444c888e80b7083408d81190686016c07481790b1a058c09d8f6e82f3079443c84e11ce62ffa074ce1702da016c08c811b0f424c04270405b80b616840df80f9034206cc0bc80e90aae0bcc63882fd02da511c27683eb28c201566cd884300aa5132179c5570dc6002408c820d113217641799133247a4c4c63c42f38aae0f9437186bb22320fac0b28bbc81d306cc1a181bf023205e4844805b001203e444c80e905e612dc22485d90ba244cc35c856b0cda23d42a68d988ba344b42ea84eb09ba174430e89271b3117664f992008893046c0048899198a11244f98ede85e706cc1a181bf023205e4844820d21561fdc1958f7d0892477435c8db281d306cc1a181bf023205e4844811b00b6164c10682f301d242ac19590d681d3046c08c805b0b2606cc1a181bf02f2422417980e90692002407c889913e644b423d84eb09ba174430e8ee7124e018c6cc8f8c85e705b4179874e81d306cc0df817900b60d240048899029a1214899856b0cda1534074417980b60fac0bc4449836604641068009113230bc440417980b616e41f287d5036605e41dc94190776138ca758019185e2fdc858417982321f54004805b0b76279c08d88990d0a06fc07c820d089205e481c8dbb0bb111260b6838d08921fb66df85d88fab16d402dc009037e046408d80f911320a4c43c828b0b1a1aec00e819d24f600240df83430232046c07c820d11320f7c14981b3069221e4145858d0d122fbc4fe8bf70af6166c3428ed3072a0e4c299805b0faa2a5c54c933913091f563ea8a7915722a34561904715751f5636c85ad102a1e1ca3f91c71315016e08c811b00120a4c43c828b0af64c840df80f90012145c02d831306022c6458b93391331016e1a180f90012016c78c474f80c6041a074c5fb1e76301479a8dfd208603a47c4420b841608244d4462d8c5a306408345938b262f4a18fc31f0fa91b0e22388ce858b19cc2b640d781ae0b12002c1e30009163e30a8cce807f00fc2c744e989d21b0a3a2c1f90e89110e2e88442843f087c3a747e982ce40b2053c941014d16960b6930a87af16941eb47d58406370a3e6c4471ba91eee673886c8f530bf44b644818ad21202179c13d05e51e860b588bc8f3b30ac177851c85930af41648e5e8f1b33145fe425d84c6097215dc8bb002a0aec16146ab91e6111c3558e2a8683002444c84fd06811cc63c6873115791e6e36d91570fce1e1c25c88c68f1b472454d40c9819210a2398c3e9154d1b164fc86c52392283a362cbcf0f362854362830b13f2477c3c2872f0f021d941f894c113ca0d2c39892a10be20b4450682951a6d1b165e786c50f1a1e7450846c58f3628543c68a110d8a27e44e983f112ea081c43188490efe284c3f986e50556237c50646c593f20d3c3c68a110f36285436585dd0bd2284c37283f112ea0f8c1038a090b021b1443180b528be1df429987a107ad1b1617e86c48f4f08cc6fc47a18c06192a3b7c30b02421dba3cec58107c628223cdc3490f360d144fb479b8f360d24507830b03061e3450886d70e62459a3cdc3f112ea0c2c0c1878d14221cc44fc86d912791e365e783ef141e27e48c687850fc627e41f78a0f0db60fcc4ba820709810ce630b95010dc6199445985f50672170a3b9c07710f51dbe39880068ebb0cbc195821526a910860838421000d1c9e16482c71cd91c7e103820114051bee3458691183e328421f46c99cf224e2362cf270612186405c46c389b2138c1248ee68d57) (ReplayFast.packedGroup 6 0x241a480d901ba008ca7b81210be6186430b830d18da134a2e6c0090b9a047c2e682fd0dba176c30c864c8bb7002418685cd87da0fc42e6800907e60d143628349061620dc4b78b4b1df62ca22e6c3f100120d2404a800907e20d244e483f319b61b741f383ed16fe2d245c78581016a14cc6d445c9a39240ba240c481229d02560908095000d162656386c48ab3519c40b8d828a971a9c45b453d87da0fc400483f30d8a146c22f8b49171e149c56c40fb81ba03641f980fb194a319a28fce2904ca3962231c0091546118c4e94519943e282a285c3f100120fcc362845f171d13be66f8619004602e2258c0f5178d0ffe1a485fa803f157c288836709ee1ce402783670f2e1ba41ff801f299d0f5629e9348867b016c1a5423d8c82152c11e834a85ef067c35d85b30bb60a6414942f5811e497c98b42c5a37e1ed48c742bd85ee0bd2151c47503e909862a18e6308463c8a0a2c5f127523a520a0c2611c91014e32785550a9e1acc41d8053054642d2029c69f02ee014c847830c80a71a7c0bb830d017620ec327854f0aae211435985510c32334c0298895028a1b9471181db0282255c4ae8d37051a4a9c249834a854702ec41d8c1b0292340c01a8d6505890a6e0b4804302da002444c8c2f07aa30c20c8c06306561a7a0c7c8cd0a8628fa0a5d45712c9043e78082bd1e69008e2dc8ea90b72008a06fc583015e037a04ad3e3021e044c51e40238046190c2858293012a0d240c84095831e15ec011829307e202544e4814b033e14cc1868589016a12520c8c3e70bf1063e31e86430b920e14444414b833e18f4011854f0a1614640a24033818a4a92011c14b0a9e063c0cf828d0c7a190c04a8023072200cc17a8eb300a60184143804503b64a948c584cb07e900ce28585188047190c285863d04f6008c2a78559031e067c2588095078a0e448c58045013600cc7598061050e315419e8c6f0695063e13d80230c7a190c0cf850b09de15a41438bd8829709ec01180950a16052c33786b50532173488981910242025418682a28297052c143818e8297142c31e827b0046153c2ac80950a32147c14582990b9a0d2c3d482a304a60a6c0a5451f84f6008c2a782890ced0a8e0cf84d2812b0254348868b0a3e1a641518ec4812b1a64004889901291a6634c805b001222640cf863d07223df434e86b50b464d448fd87050c5a0a2a382c0090aae0a4a34ec55700120a4c0cf854f0aae18f41c8910d0d32016c004850b0532173c35d8899052615645f14699833e3faa2acc5f305320b720cfc5b9033d090e2dc8242812b142c76382b7012a1562342c20703fa260a26ac58109a919b6058858121aa476a332cd91057e373a068c0b101a1135636885ac84ff37646c18d9f287e01046f0827f0f2a1c443c590730f1e14046e2880117aa325484a8d6f1bea4c0a13fd4671b05088e13f82230aaa0cba111c4d5050e09fc11184dd09b6220c19582eb184a0e2c13f822309ba136c441832b05d614944ca82a79b62240407a80ba84ff0d1426e82a71a2a09fc1a4862d211e44bc80d462da17e530a153c69f04ff0d141a485b90722137426d822311060e2c08f8063054e09fc0bb81031a2a44bc3168af7266e4fcc190901f15d238bc579462d888e20f22ecc3f3113220fc35a45d5a18a23d217bc06505ed174614a88f88b4719bc88c41a78196069a2c4c1211396001a2c3c6990d4616b22b5c3850695153664c8c628a7b016c3a845138a264972281d17b0779138658b861116bd0df633c837c812b16dc04a44cd80b6416225fc05b29c912ce10a92d286230a145f781c8854716cc15143058162160406f430380b6322a038ca99097e0c144ec84cd150604bc53c8303259e2aec259898d0402044c188873100e20ca451a8dd7000d133625f8a790be20c144ec8113096626341008a990d9e4aa418a87810eca0b4414a84cd0e620cbc9ef908f1561133618289d9097e29e454c807109c228d2038c3150be2044c95487810eca0b543bf87f30f0a1cbc36780712762133445a44e189c21b9418289d9097e29e454c92a90efe1fcc2f882ab1a8d138625f8a79060a276455d8e950fce1e1c9548a98897f2b0c1a2830513b22a6453c831515320c144ec8ac3069228d408784b3131a080454694bd22dd0c1654c8305146a03e48e48aba860b0c1455884bf1576114481d44cd8cb24a52182c305097f0fa45524305896626340fd8abb060a2b0c81d8abb027e12cc4c6870508ba1cc487886650dba185c45f8aad1532170c1ba80b10db615ec8a8430594f22aec366813f096626340fd83050e6222fc1ba90f1155a02c48a892970d461f743f98cfe860b17c408a84b3131a07ec43a8839282e117418287df0fba19642668a830eca43643118edb252a05820f8c05b03e112ce54c800907e24e3c25f84b3020d12fe7dc831514f112ce17e800907e22aec8c687850fc64e3c25f44b1801e0064123875a8897160436b92908893016ca71402b80b600aa202c0430f1a4ca21e8c1830cba0f4216ccf4105b20e4482242d9880a400c299826305b11016051816d0d390b66316864f0e610b262818dbc858f16345fe4261a286098c1308d868587099c12f82e085770b8c2eb840485630b0c15d82c705910a76702919c852f0c8429f884906c21a9c6a8427f823e018c137d10d1efa))) (q (q (ReplayFast.packedGroup 6 0x2410b478d8012214a3c3c009109d1de600489908ecf00244cb475b801226223a7c009130d1c1600489788de700244c246b58012266a044c50101111a76004899e8d3300244dd46918012269a33bc0091359190e00489b08c7b00244c5462f8012264a2fcc00912ed176e004898e8b9b00244cc45b7801225f22d9c0091301167e00489b28b2f00244b94591801226822a1c009134914f600489a887eb00241fa451f8012267228dc0091381142e00489aa8a0f00244d1450180122262111c0230445106628085588297025478384191b32008c7b18dda828b0d440a240959b32008c0a58de3012a36ba0a5d459029511ce85a84730d76165c63d84ab894a34dc1a54473980212ac23984a489e703d4021830315bd13261b2916328cd108e80182c11f6d102636f83e507d634ca1f9c07707e50c5e18983170e610fce62f937e87b3465490e4381a3ca4f92149c51f1b11098600f870883d315bc317408b811e14041ec8d6880c7022c13080630846020c1f9808b041a016c1f786e30aae0f941a194b503d205d4327860307d60e041478409153e261c5548a6b15462a248538209243a162c1d387da84c3108c106805b24a5022e1f584230106016c04283f31132212c106834303420fbc0358e390e8e2fbc0458021055e0a4c371855707ca0a3c0f4946109920982149c423041a016c1a183f31132020c042884b1c722fbc083834905260fbc81b88370ff113261588023288e230c6b48bca87e32e441f889b088470fac1f2834907de0fcc03583910962041c26486c5139e0a3c2118b99136a2b7479444239f9e356c21189b089930e44258810707de1b8c5578938896316d42dd847593da047a231cb93258626da149c05b01060a4a211c87b16fd105e02d904f17c5103e06385fa87e32b6c69343ed9fca2fec7cd43e7952e53f454a43e1a0c64c5a1c2c9852392262a1abc65d0b7d0be66a49333013e15c489542c980b61bca149ce391ae10a360f28be284c3264c2c88aea84ab141c1644235a42a29da10eccd1057e08d210cc02100222f4a0c8ca5115ea2ccc58c927116d104b6095812d0ded05160c181d681f7105c20a88ba81b70024149406981ba036c04d917301b2099407d8069043a08640c882eb028a0a1c00492ec8323087410c9077050e05143208190843b16dc2d9814505d602ee320832a80d3026c06c826501f616e4297937b20a643ac04d80d904ca03ec41d80bb00c201a4324839b26ae13240fa8475081d086632491530eba088c3734069849e01a463490530136036413280fb107602ec2e188db08e6086425994e5064e1284111915284330cbc1c589f081b303646f68d910846379a06ec38d01b645cc02e8c6907222fa407b80dd0b76051641d80bb1282170c2398eb081bb037407dd0410a864f8206ec05d18d220ec05d8be901ba4b7489a828509ca3ac423a8439014503de41d8a81031d037605d857325122bdc7cc853f0b8613146f740db8466026c12b80db01ba03dc1c8946a81ef08cc12b80dd04b203dc1c88eb881ef108c1c8904081bb379c6ff91d681b7026c12c82570a8641041c880d98a86401a04dc26105f23c6a04ac2551b81014e2f492aa80130fb40298023051a037406c809b012a064c0fa80f7000a036c07d8f3b00120ca40a483f1127103ee04a80dd01b2026c0c981f5001203dc194814907e243d474140f780120fb45e7814500a6008c14680db1e95025600483ed179e036c0298023072635dc1f68095115e03da04ac0fb07c2026c029828d012a0fcc1a18d17043a167c1ad40fb85fa014c011828d012a0fc406d80f7093a14241c940f787e2518204dc0db00a6008c00483f1012a0e4c6bb83ed01f6128c6dd809b061a518204dc09500a6008c04d81e301ed03ee0298023012a036406e809b03c60d2c33a8d3706ae4fd407bcd1701ed026e04a834b00a6008c06e80d901b600240fa833b01f6026c3d4814587e20fb4a3040fb80a6008c07d409b9b320cbc194863f05f5014e029809b01f7036c6bb839280a703ec66d80090652186402980dd01b2025411280d901ba0a3400480fb0652086404d83ed00a602541f881e305ca03dc2728145054d08960fa858d24ae0bea10cc8ff0292416c19d81f481f7036c04d800901f60a34327810707da3d2c1f884630e6103ee17e864f023d026e04d83e7051a0024112821919b60ca432480fa844b0fb40048bce84330e2c04d814307da14cc083828d07e20024362851b156a2b5c293850a813714cc146800901363504186853d020d05160df8b1081370e2c944809b051a014c06e8009024206cc46088950f5217e4083409b87164a2466d86490c32026c2e18cdb0a9e155432483ed07ce014c146809507e200241f984b10432213424e89008137153c2aa838b25120f9c029828d00120fcc9fe90cf27b604840d981bf044a2402029c0db0012026c34f8053023d026e05d883b01b6011406c80dd105a0a3404a8009065205141a5905b18de31b44ae84f301350516004832901ba036404a83f1068632944b840f188be051204ac09519b60a3400485cd0692048404a85f30d2a0d1407883c50d8a2b1c2ed40f18b9a025431f8385033e036c1f980f10725176e46a80d901ba31b482d8328812b00242ed811f06920fc40048095106e12522fcc3f100120fb482645db8b9a) (ReplayFast.packedGroup 6 0x8ec5898301030e0c2c08a800704761b941f183ef01b60e7407b802d033e18fc239834b094a0e4c34184fd0cea444c3ba8c64873b0fbc1f180db06ae0854074838d27f245e48f6828a86af22fc1c684b282730c2c080851f0d8a04e45a2845507c62d0c0588881151d04e61f7813925120c24194849482730f8c5a58b430a3e0c2c0fd8138830f0c2c08081150a3e07ec37283ef07c6525489f8b4b1686076c09086c51d9211545a2949d02730dd44018d4a820304041e48af2820304e43bc8101147207ec0c38af50536160405886d708ba454422f845115ee0dd44f188bf15dd04e614d8779030e2bd40808a3907922bcc162839d0abe0d5c09c8af9072a16040fd80b10dae454446988d7078a34bc248851109ee2bc484d865f07f608fa1cec10114720f245798779030e2bd497e829a86af0f240c3829b078e0fd209cc29b0ef2061c57a810114720f2457982c5072a07ec36b84c10fb616040589151073a2bbc8d78af106ae0ebc09c4357820228e457791af15e21de40c38af5053607ec36b84c10fb61dc41628395052a1034964868315d104e60808a3907922bcc3bc818715ea07ec36b84c10fbe1f241ce8aef120e2b848d78af102721f743f9901115ee0d5c69b8ae8873b04e41e48af30ef2061c57a829b020228e433c81fb0dae13043ef881d0f821604058915106ea1f8c46988bf250a244457b93b50bf6358c30183f7084e410c1ce86310ae215bc72a86570a6a132209cc1010ef2061c57a829b14720f2457981fb0dae13043f08719016204e44f143c987d22baa080c10106922be2080c779030e2bd414d810113c602c4538924b0e321f8475b8af71d2a2bcc24c8aea875f0fdc21a8683074e2ba214dcaed07be2baa107ccb9274a1a9c8ac410181f204020c3c3eb15d504e69258a7082032bcc414834915f21b3490e87dd0fe60404340865d06862ba2080c34915f2016c2ee93b510a629c417e806881870f6c1c9408180ee18ba016c0230d16030c1f1802d0dba02042f985f5109e0f241c985c30c2e49ac06d40c38186020401686950be617d436e813907ea1a2c08081771ed61944a6d879b291611d44af41398b2a00b42fa86dd0d1630042e187611ee230f2061c0c30203020427880da81870d2485f868b0dba04840639011183e00b40408f7d29b60a2c06d40818be617d420085d9005a43fc60080e6805b00b4441802d0be617d420082991c8100b601181870d2a17cc2fa802d1ed619ec30c913501020fbc1f587ec810317d42f986951ed600b430c867b226a446406383490c4e120c0408121004a30343238dbf0ff6083a040c0850d2a17cc2fa802d0c3219ec89a91191ed6120c28b8dbf2996031c3b0855b0cf202041e283af07e20404081867d1cd24cdc47782b91fa1020634a94cb0bea17cc01691191ed6120c3b080c7071a0fd409c80c301020fc209cc08302020a6c2b6410182720402241c76109061524a4588190f360ec4a6583f49107008ca6d4881a49648340ae479d8f3a141a43fd24900e1078e0ec81e303ca05d44ac910c8f37185c68e87608d5f31bc1e24059810a01622a9c14d0f3507760ee8552890315a424040f1822603c22a6c54d190d0ce62ab83388b971abc2e540338b3a00ca43cc19f04fd03b600980ec81af025c06b400583b600120ddc05b03750b6616c8e0685bf097c16f460da6c6150a00bc60d002d1e6e22f879a90e303cc5fa46a982da33322e5c6bb0d5107e627585ca836307e40d848039006147a2d2c5a526b120d602d883490db1334106849300b647b4a728e18871f0e441c747f997ca20fc63c438f80b637440e7c0f9041a016c1938557123e073c1c88449099a0e3c3fc87e890d3016c6e8444f8b76113a432cadb1e5116ce02d817688d30e54234441b8836544a20ec7d71d7a16cc20e479d87f21642361c2870f39043e08386c3021d083e78d820f12a9072689a910d0391092612480da805300a4a584857a0aa0734926485383e2016c03181768c77185c31d484f8532036a426c071109a1c145198a31145a227c8e7484d909a1bcc548950f152d213658791fd0f0a2aac80e863c90973b5412c8e80908f0c6c29f88b70d4e3e0a420c28701b516ce10385b28a031ad45998d4916550fc62808950801300241f844638012118a1c2c00907091a16004868481a3002406842f780120bda11ec5010479168e28085a28417002410540ed8a0203b208cc00902311e6e004879a8aa700242a946c980121b2219cc5010671148e28085228b9714042e5468f80121a3a20ec009083920fe00493a282ab14040aa44fd8a0213f2278c50109e120e60048c2686b300241ac41718a0205c23a3c5010e8d10de280843680170024005401d8012007241ac50110fd0a8628082a09067140466348318012231a3f4c5010fd120b60048cc08d7b002435e40a78012029a414c009255d122628084888b4b14042d2461d8a021872061c50101850496004812488071404201482780123bb2412c501224906ee00481ba90371404890419b8a02066a22cc00908b12066004907c902f14047af461f8a02187a337c5010cdd20562808d528ff3002465e47f18a0225ea3f7c50111051f5e00488f08fab140442647b58a02212a3d4c50110811d8628087608b2b14042ca463b8a0218ea3d0c00920110b7628082dc842f)) (q (ReplayFast.packedGroup 6 0x5b4077814d025a5114a26812f1a0a03b2097d44d1a0a37aa096cdad1dde0134a26944710aa3c82077c16d033e13b40bd80ef06e61e54383812d025e3ccc20f8f40825f05340b6819f025e304c6fd841f05b104be0cf8f87083e3e4a096c52500c21a240be80f906160bf408180930e8a4b941ae40ef833e05ec0b684ed0a660bf41f7814d2056403c6f58f211d4a3dd429280610d1203bc11887410e1e30dc066809323322c02077c2c11f820b8c9f340ed9d4a3dd2064c02d0c9d02fe6fc80da813303a442e805e812702241f18093168a02645a68607017e4124547808907de2d2c29f8b9708a618c4410880720ca2d0a04cc0990d8a022407c8138817f02643628093168a03240444099817e147c04c8b4301622a3c03b820101262d14925845508ad02fe0a6808905fa0c242778f2681330f8c04440938126022428f83e325122d0c1ba8099169a0fbc5a58a8f08b6352204cc0890272024c0a480890972147c00a82110d8a080404c86e525124b8c155837501fe42ac875880309520fbc5a18d4b1695026604484b9002a2a3c3628b4d01320fbc5a540998112147c75b80be8127022404c80f902722a3c04c832b0112484403583911162024c5a64099813202243628803061211845a6861701da22c405c839110f103b604486c507c62d0c28f82010612200c05183ef1696352c0e983752151026658980890a3e0264362880306120804097815f0e4a1c6487480bf87c62d0a04cca8f1626022407c81010602041c09c832a8127022407c830b0e8a147c1f783e31696467c5a1408981263d3c0808b49169a1b4c076808907ca2d0c28f8209277617bc077936117561f7c0358b450f8212fc083830b207204549ce409381120a3c044855707ca2d0c28f8b4904122b340498ce90ebe1c6c3db90e918fe47fa049c0ed04660f3482b408987ea03b404c8133169a058c04481f1039e0e4a044c0ed02662d341488b451692147c5a586d7041202fc26187df0ed2024c5668089064e04045898135025902261858093159a058c83d839502662d342ce8b490a3e2d2c36b8209017e130c3f0880701da0264485890f02ee0e4c08185330aaa153c65c85a90b0e15f42bf846f168e0ec43f88089169e16f42b88857099242b47d2416381da04cc5a68291168a2d2428f8b4b0dae082405f84c30fbe1f2404c8375087a2c4c1938a8f07163a6a099c627017e2d2c28f8b49151e14fca528133209102fe81a83f501da02fc5a4412d951e184418087a705c103b640186c50a3e2d2410480ed168643a438c87e108be03be28f8b49041212f2076cb490a3e1b141f28b4b1006082407693a500521f7c0e88723179e057a076c45f0d89024e5a480ed0d8a147c487890b1696117c2c180af06aa08249d280290ce2332420d87db0fce01b403990df22021bf42b0808f01de024c06f88e881df0eac1cf929b025a1d2206fc0af01bd03b613d891e81bf060c0bf81a8817f0a44182407d8ac2023c017807d0dda1bfc8398739054a09e204ccb4916961b5c035851f0412026405f87470982464c3ee81cd0162436418591050535026604c8b4b169201ac28f9193119602c45668163168502665a58b490a3e0e5406f80ed07e2026404b843881db0c2c0b3816f16922d2c36b806b01da10e45f88195168e310459440ed96920a8c28f40df82ce0214041806b054610da05fc0df1c722a3c5a5806b0a3e2d2410483f5071a02fc0ed820d01da41ec1ee8acd1452342c58940ed86161b5c1ca83b3168e11bc32d8663169e0d1459440bf871a0fd406f8e39091e2a3c1c88b4b00d6147c5a4820917de1fdc5898d0b159a167483d8219017e0e541da9135168e1394296896701da40dc012885329ee128a076c51f0412041c9d28b1f0fb6214ca7b87d10616203c5a740df80d6147c5a4820902d203b45a586d701de0fc454780df185e4d849d28b4324362b340b1c38d20f503b6021816300d6147c5a4820906ee2d1404183e516862a3c537838d21d2188c0768fb10e262c4c86f862b0b262b321bbc06b0a3e2d2410483e5168643a438c87e108a212f206fc16900d62a3c5a4851f169603bc06f830588a22d12077c0ef054702a48c940df969601ac5a483f1185e037c5a684f325cd037e28f82090a7e467c06f8b4325622b32099c51f10161f844038a8f0cf2242c4878b4b0a7e22dc90194a50afa15fc2f685e12135032628f83e3168602c407c830b042a2f845a3818507de2d2c3a2814d1216243c1fc8aeb027204545a684530c0e17bc0648429013e02743de87c50f861f1c452871d100e10ec1bb90e920ca04ca0e9c51f01622d2c547814d1d6e01dc92581d3169a0c1438a8b97005a2d2486c834906161ab48e98b4683a71b140e9851f1006529c5a541d392d2167c3b98070830f00b4a5587a921fd052e25680b882730e7409c86e507de08540c380db029622fc09f92e70c2e0e2c64680f50c960a2415194ec82970e7409c8a8f020208ec5898301030e0c2c08a83af03c6052c3279119005a105a0a5c1d304760e4401194c322fa052c22180b8875f0f8c1f781d304762c4c5a18b4b0a3e0c2c0fd810126ee0ebc29985550a9e0f245a78b97094a16643368b29072a231469b43c98c8212341a282dd26424a2c17b43af8dca0f8c1c992992896136427285a710a10e7609c8a8f0202) (q (ReplayFast.packedGroup 6 0x18600280e680b300442dd844f18ba12042d8847b11ed00862d0855b09c63abc8f387ba802316e4002801100c60fbc2d984b1020e018c6cc89e11205004600283ef00c63dec1478869028e047c2ef4005851e018402c832b027a00141a490e300b608340e081f50b62025c9f583bd077604bc238883a800b018402c832b027a001409983b9077651d47b384e309b6004401080970a5619fc21c8215037607142518695184a0b9c2dc8f37122a2bf479d41c58b7236ec79b41bb80b20cac09994190c46113a099c06100b204cc1a283ef0cd21b7c195800505fa16d422785b9046e188c31081bb03b21ff40b781c5220e073c53a84b7147d073e48a8410838b1b7c47b90b1003631e20ddc059065604cc334844f0c461b7c2da8061027a1fe40dd90a508f207d40ee883a8377441c928850282670164195834b1a6e19d4173844e80b301841938059037604cc1a58d37261a33e2099c1bb00b201840168669295611e42388133107506ee02c823d00c21b8c1dc83bb1ece31742718019012e185c21c90b080b301840e7834921c603e402d820d038216c465492e7093a083402d80e90dc606ec32585230c2a0edc02c90b0837718fc2274061865e0ca437186190ad20ef4091806082e328dc4ad89dc80c30cbc37183290c3215a41de802118ba00142da85511a6642dc28e85b120da0d2a002c28f203207b400281bb05c634dc0b884e30ad21c3403086e306960cbc63782c882e30a3c80c81bb05c634dc0f682f1077a004400c8097038a05c4204834a838b0a3c1de8019219a13648f1800503760b8c0fc81ed05e20cbc3718d330bfe1b8c40a41bb849a424c12541aba4d60e4a0d2c421007106565c88d270c8502b605680d282ff3fbc8424169a6d20d620afd1fd061500565008015149d04ce0ee8688825f300415b41279fc634147894125895e414a075cf15007615142688eae814310742d9882c80af09ec9a9827480a30f0c723403b80762a1201cc27f072209fc7f28f0b11223f8c10d80511c8600e40928007034a3e6c0478561024e04bc98b827b02663ebc07182bf21321cec3a0873f0f2e1c3c400815f1fb603ac9839097014221dc02b8d4a82bf3f747f0838d08e23f641b385110dee1ce402b85c11eba3f9c96e8ac1291504ce7858fe51c86049c7ee8125000e3e6c2b0812f22360cc4862412f9fba3f843ab90730df21cec84c82bf1f5e03fc6b28467025d049e09281268143023c39d874120e61e5c3879317260e02842c584fb0df9049e1fb84d2824b09fc02881a1024a3f847218f9b024e3f7407a830327f5049e7f285611fc6010c0938f0b1122086c1b5813317964d2c39d87390b8e1d447d74133820e017420a8fe70d2a441c11784a6824f14441c68fd8824b09fc7f280511fc20f0c7ed855f02063c2c44881a11c863e6c0928f5d17964d2c0e2873b20e6446c98b818304fa34e2092c04325f20f7c0b48125050a24ba028ce4304fe3f8478580391fca049c7cd856102660f0c1f682771fb60cc413d80510b4a2f2a099c1bb0615049e0038f0b00723f944488fe302661eb4402815f07863f6c2af8051192e482c655857704b2196c387874121321f9415f911710563e6c1f6812704ed057e7f18fe502663c2c01c889104360e347ec83670a22057c2ee8f9b0ac21cdc5fd8e650cc2256c049415f820e001c7858fe31fce193c6164133800e3c2c3ac874321320afc7d78f9b26060cc486284d2825f482c7ed412d8596001a077d3170eae1e4c2ac40eda62e43ec83987ff0be22ed2066c54b0c71026607c830b0e8a024c04c80cd01da0bf49ff87850e5e14cc07c830b02060f8c4b480b522de15ec59b866f0d8103b604980f906161d1417e8099019a067c0bd853301da0e2c9ff8781103a0da41f18969016a24dc5c18afb0d4e15f42bf8d091f06057a066c09301f20c2c3a282fd07de0d743c2872f0206238c8b78b8d1a6e2cf204cc16d05fa0e4c1f18375013219dc28f83ef0b3e160407c830b020607f40974099825a00bc0b6839306ea03b407c830b05fa0fbc0818215029a033406581330126385403880db013208ec5ca8d110f0a1cbc3db83cf0b0a3abc0bf852f01dd05fea2394331d4a058e1328f728133024c1ba83e301f20c2c17e83ef0206085419586e506ba1e1439787b722de238c04c83cf167a2e34a25857b216d04ce049816d07c624ec49b83ef170204b4066839301da0bf443186d90f021e0c40e8807153e04cc11d8b8315f6212414b88470afa15fc27f815f8bc6426a099c0db04f600bc829815f026609947b98f7905b63be20afd05304ae04ce7679433260e1e8ca33412d87de03e4185816d07c60e4c1ba80ed025a04cc3a28163013e057a0b1c09301f20c2c17e83ef020619dc2cf8581025f4ffc3c2872f0f6e04bc1e7415f85fa024c06d835d04f61e146cd871b011e4c5c3ab870f0f261be4050946721d24c1c6f24133953e01c43a781fb1a9504be0e681aa825b05b41c980f906160bf410a80930e8a0d743c2872f21d614bc08180ef90b60c42076c16d01de0e4c076812d1bd637cc70190eb012249dc6e6827b0f16159c92d412d82da03bc07683e307260fbca23812d025e093c79c822b098a3232097c02f06e61e2c8398d0504ca43ac818827b10223eb2096d0271e42099454f80710e9e1604a48809281db) (ReplayFast.packedGroup 6 0x1a8c2c18a690cce0d141ca83b107ce2a1a126c0bf153a214c12591c902bd092e05f83e91552072611d94cb0dca0854016868d01921acc2c7839103923df4124c28b00a9057e038841d152e28cc55f802d030e1a4c064864d0a6615543b08527266629b42c0866715560ea455140bf90a602fc0af823d945a4724519415f90a602fc20e80710c4e05340af91fd0de608d411cca91046f0f7c0494235a52e1f8440387190d961604058929f1a5e454487492b9013e34c20afc853017e107433c862700e2053431e8a9702be2c3c11a8785078e1604753849b0f6e0be410d42358e9647f41ef8aaa82bf02fc429815f154502fe1f483e3153e02fc33c83e92996214c2528467047601c4365858101260d3c11a85710ade1d3c185889d114229cc53f8aa1016251fc8fc933305fe04d43c2809d002e1edc911423580e252448fb8704817f085430b8db2800b001405f4231800a1402117c00510fd087e0028840843700144264219800a09220fcc00516490646002819083e300143424071800a01c208cc005023107b600286c883bb001438f41db800a272a0ecc005123d00ae002802a83a700141b641cf800a0e6a0e2c00505510706002889e837b001450d41bb800a4fca0dbc00517b9066e00286e6832b00145ab4171800a29920b4c0051445051e0028690826f00145284133800a27aa097c00516e9049e0028b0c81d700145b740e7800a2cca070c00516d1036e0028b4081af001449240c3800a24a205bc0051405029e0028b60812f00145ca4087800a2c02040c00516ed01a60028bb280c700141e183d3283612341fa4055800a036a01ec00507e900d614f800587d60012018c825102e13ac01a4025a642449c89d4021856a1c9c7a04011a5ce4f1a004d19d242e0a72002c28f00120014194832f0c321b8c01083ef0b6a42dc83f8653000a002400885b901460e4c1f7850921e900860048005065e1b8c00885b9065245ac016834b0342416c2ee861901460bf42d083ef288e13b4661844f0caa01540b84005851e00f41f28083010a00240b7816d0062004400280210dbe00b437d80c70d2a1a2c19588f5004a122447f86bf014d0086004809305fa00f41f7828f07ca01ac010403d851e0024002803d0fd2112201ec03d0b720204034806301260c2c3a2839306ea16e442184ed288e002417e80050b420d743c28d9b0f6e0f8484a870123fe1ffca19879704ca4c1c80640818b7243ac1c940698b7200f412d944c80c713b401e80050b42018c6d08da51b5a157c757406389da024c2dc944700120bf400285a100c637a46f28d851bd6096464b90970e8a1ffc3cb835d260e1df486f8dc719d20f82031d3430f1e200403182590f2a1c443c5879720e6024c2dc800905fa001403482931be632ac3a2835d0efa437c6e6881119d24bda034c0050b421c0484b8dc880c716e400285a11c06425c6f8403d80120bf41f7946080630fbc01885b90b760f9401e82f310d206dc0de80c30c9500f61f285bb006200442dc800905fa00f4a6a864b07263e14a2590bf00d100f6004832b0b6a16ec04980110b720bf4286848b22e240e431188371282113c55187d5227601a2018c00902da0fbc004838d05fa01a407b823480230fbc004801100620c9c0318b1d15fe024c01e820705fa00140408339170e0d743c087c90ed2139c48393e517160fdc3418b3a810300240498327163a0f945bf8aa3040e0bf45c9881f0efa437ca5f828f15b100f6004809305fa00f2018c00901260bf41f78031007b4da4321403180120bf4008809307ca0fbc04b803d02060d3c0a682071a221e143be90df00c62a8c4a2894916fe020404380b1027e0654243806b006201bc224830b0346027414781d715b203843158136812f4da45c840878012024c10383ef05fa1b5468887850fc602049618b8681030024049820705fa34443c287e30daa0fbc01e92810102118c043830b00c6045457f408787de00f4004809305fa00149c2834726d21df43b88b8b16764c6457f40818012024c17e85e9250100f6049803d0db61b541f78b90807b0fbc147800901260d3c17e85a1007a0f949b48643154625245c88ad916fe081c4a7858b0f0a1df43f190df010e33a411c8aff0692118c2f584cf016e18dc27b821e80c700247ab8092807b002404982fd083a0d843c2871b051e16e401e870b072643ac79d8e82807b024c2dc80050b423b2c7668ebf1c2613dc2af8e67007a3a2c94a8fab07c209943c4401187de0042030c08114e50046362800905fa024c0b48093105a1b1400482fd002101660c18d7a80772e443218859170d0026073806307de10741f2839100d6001414780930012193c06491190bba008430d8085010600ec24491c9172617dc5c54021906e190c4328b9280130a3c1f2838d07de01ac0498021106e0022010c093163e4a2479b91c9004100ee06484a680430c845c8400587ca0012008c35d0f0a1c6c9b48e5d227a190a002c011000a16842dc83ef00c201aca238021007200ec1478059083a025c185809306e60d743ca877d0e86437c06b87bb0e0247f404340d78b42049c44980ea812f14b48f3402180c20fbc2dc8011000a0a3c02c85bb0b6a035c23a86b9010a020c0cd843f125600fc7a783cd0c2603241a58775077a025c0108bca812f4cdc89891c90125))))) (q (q (q (ReplayFast.packedGroup 6 0x4ccc70a923710f5021e043806280a7018c0438127040e018c009805307c62c242c0884914f5014e36a8133024e081c02985e9052e28aa029c12700c6477c3c2877f0f061edc3f988070256236446e85bf00a64ecc1f190c715f61a8c32b86590b0e15c404e80b1244504ce03183e300c6004c0c7813302562bea099c13315ee1b3c0d08127040e0d3c05881390b02126c753947f10921e143be87830e361edc40390e923b6352426a802f009e1c0c65585110e121bac1bf860707ae30ca043c3e9010d04ce367806301f2049c1f48afb016204cc3138bcf0295063e1f48b048297049c3678863267a21ec46c88dd0d8a01dc03641398d9e049c058806301f204ce099886f00e104ae1f4806280db02c42c086d9040e0d3c3c2877d0f061c6c3db880721d20f3c95c806d0a2215c42b792690a8e195c3fa83870dd6182c1bf412780c60fa43174105a232008c42240e38ade038c36b87370e661c1c37c8105253e493405583a0820b463c3f088070e321f6c3d78209013e31dc6a490650ec643a2031c1012392018a078c1050de102b603780ac81c714d42bf934081bf1824187853f13bd03262ae865b0cbe426a05dc3831221025e1fc81ca80cf00b4476406395fe1d9c0808207024e1b640338a7706c61e1438d809704ce43a4031409782021d9c10381270db20d8c3c188070b5a049c2c0806280fb218c3c287b7237e157c017933d1c2a144402784f701621df43b882f504ee32bc03e812b10be0cca033c1270ece040443187850f6e025c3b3812714ee040436c80bb00ce27a4194807704964a240f040678ece049c53b810110c61e1438d877d21be1e0c40380c915961e043b4874d0db2019c43d8b071bf208cc06f826d15ed019e3b3812714ee040443187810ed2081c071806681bf037c05d40e38176049c29f825f15ee037e19388bf01be2b92064c5830f1224fc12f86fc817700e405d80c881bf4b0458540bb807209fc3b380bb13d201dc53b40c9820e001c13f817702a227a205dc76700b628f40fd8127017614cc080806792d2019a05dc1010072049c3b388630f0a1edc1c9809786ea3524033caff00c70f7c5834061807209fa009c0e30026462c071849726360184009848d06160bf40818063064e024c3a28097068a1e1439788e322de2ce2031c0e3092e0184009848d07c6019c98d830b05fa040c03181390e8a0d741a2878525161cbc04c816080cf2edc23c868880c70cac030c0e3092e01841c880c91e9e00e2030c0e30d2a018424684c721ae3df4137895703922faa030cc290027038c34a80670026018400380e3092e018c370864d1e4d019e03080e3092e019c031848d0dc21ae435f837b107626f45eb80de80c3038c2468067033e20ec07f84970722036403180610d89004e0338013004620ea009c067002603c403180bb0296047a078c4d30d3e02ee0168c608027019c0cf82fd07164c6c03181db01c614cc24684c70dc2002c51280b50af6160c4e1883b01fe26f462389e7257a02f4009863a80cf019c07180c900c6125c06f406780ce018c1974067805a434430c832900c7038c24b848d00ce0f8c1c88695098e018c34686e1017626f441d40bb8a1a187c64f856c80cf038c263817300c630941f18067027a05dc05d839280c7038c03184c701e205dc3f4817281e31afc1c6928501c61a5424684c71076255c20583e3051220fa071c0e30dc244fc05181872636038c370913f02421d72071d14118521b84078802d17ae038a078c11f07d24c6c3b740e38d2e48145e24061831e018204bcd1127fe025a06fd31b04f1013629e8931125a04bc23381a516e2082c36b81e316f203c452992970fb61f743b890d90fe6013413d80df166a1cac8658fbd0cba07fc19b916d0ac232bc98b85710d02027c07182c50eaa1d4c2f282f516b21bd43f580471bf233b42878ca281bf01340f18b79025e06945b880f114a64a5c3f088070fba1fcc3ef876503361b5c69b81010bf64ed414a88b5022a0df416880f30d86161c12e8730809b078c5bc853d025e06945b880f114a64a5c3f088070fba43643ed90df0dae082c498892d15a6160c05788cb1a9e0a0496d802f013a158402683310352183c080404d825e2b4c2c181e316f214f40d28b7101e2294c94b87db21be232c49689311a9e00bc04e87e1100e1b5c96d80af0502158406f8571050601349178771166a09c41d340f1834a02240c981e316f214f409781a516e2124c14782c5072a12141fb82c9140a03c457b428f87be2d620f1c1a516e2082c29e812f03c612441478a5324264e145ac8395089646fc3dc871d21d201ac266938a851f04bc0d28b710dae0404147817d052704548b3428f83c604bc0d28b710a7a23248ea8395058a2d620f1c089034b0fa45a64043822a3b6a01cc06b0072041c0d2841f00863fcc7ff80f5060620e2021c06b034a010c01c810708260f5427985171e1a10140f1892b1a0a441c34a90111a2e33747b0802304b23fc213ecd971d7109e6793876e84eb016c648425b871e16ca127c207239a0d72126c287050a44d430a923a834f09ec02a41458e5e060c0d381448497080c1b087810e4621f48e5415f9d5e15d426885eb0a8102fe0388853017e092c20e815f0dae093401681870d1a1a4c06486b30b1e14cc2aa87f1070a461c69793391522) (ReplayFast.packedGroup 6 0xfdc85a83751a921ec43e9921916ce34dc7428b30802f2c5c1a9854301d61b2c5aa80b10b021f5c490891d16be138409a83d1002e2cc406680df0eda1dac3b487b703ae201c1d2818503024ae42d686590ae2488a06fc13506a603ac3658b550b0249f41618295075a34dc92040cd826a0d4c2a18b55016203ac2c090e90e2e1c4c3b4839f070e174493e40bb85fa06a42a1804d16aa02c400a87d701d6007c0a68077021a492c1948d4b0e2e0dd4391928902ae04c45af404d802a06840d48543003e014c0268a01205e01dc030832901762dcca398b5f026206c439090d90f7e23845b394e103e60fdca0440bb809a06a48178543003e280403b8061065200540298345166251cc5af860d02620722026c053002a06a401a801f05222d7c0268b73121a0d1458b8b3106020e04306404d806a06a4029801501d61b2c14887d71d0a17c408a8b31276e2d9c1ef86790342129c7754015835200540a68543003e01dc817806106520134527834916e608041a18b31017651cc0f940bb96aa03ac36585430b0243a46a5871306ea0e9c944843316bd01360d48543003e005403b814d149e014c817806101460ca40268055018a37e417482e30b1a364c6d38079857e374a026c543040203ac5aa90e91a961c5c1ba8723251247845af4035835201345b881bb006a007c29f854300f2280405d9161046e2d54832880d102620743db8d4906ea4a2494294510c0618cc2f78052817701340d48035003e2dc405d8b5f046e06ec29f8b5520ca203440e814b069902ee02681a916e2150c01a801f01762034409881d0f6e037c58b947325123e445aa40bb809a06a45b8801f006a41945aa947328a2042a03cc1a9009a2dc400f8035029a08dc0ba404d806a06a400f86d7009a0534102938b274a1f7c3f0881d100e01e429f8325019901e601a804d040a06a40a6938b274a1f8438c87df0e46007c49689310a7a02b403b924b019e0744055819d01e20562026c0350dae007c0db81c5009a24b4498853d04162dac8c787db24361ebc3e88ad303c214ec29b8079027a02ec5b1882f07f2114459a81cb06ea03245ac80c520f627541ca846b14a503261fc918f0fc21c6405688070fb61f4436b90e9248a0b1495c807501220324653846d03121bc205dc53d28e64a247c88b5880f3007c01a81b7038a082c36b853d009a2dac8c7921b15a6078429b853b0fc2201c3ed87d10f5e1f7c3e48931125a2c6c1a980bb16c604fc03c8b590b0235241ba844d2572032427a4079809a2dac06280790cb6198c0ae41e18a7a01345b5918f0fc2201c3ed87d10fbe1f24697858716b203140f08b1b00f22d8c05dc45109cd01e693780bb00f20fdc23441e1809a2dac09e947316c620bc6538b3513aa294a0e2c1c5006a024c1ef869d0b02117400f853f1e0507761ef8916838b007c01a853f0412071422e820e838b052c00f41b7806a06a400f938b140a018c433886b296214fc3f08cb9294a201c2be857f0bc217a42f6909b240505d62a18a011d6e2d520aecb79068a2cd2097c22312c500d60d4812f01d6051c00f815d026e00d40e28081036e016c106813f02ea0bf443a41c582ba0d2409b41b7828e08240e283f3016d00d60ae8137069204bc053860702ba04dc0d480eb028e08240408035143a016c10682fd24a606da0aec01f035203ac09781bb00a6051c22e880b0fbe20743e0872304120c6c08a85ef02ba2eac2148635016e029c1fb8603222904462c087aa81e3044407841c9a36606c20d2c5811a92434c3d54035828e020409781dd0bd200d2071c5550fde0a642b64035803e051c01a80b70102029c03b8822803f072403886f30412007c44b889b034a0d0c1a28a2d00a62a748a4939f0ae20f64049865707be2a4407182c4834b2a1c03886f3003e014c0d28349153a19742f59286834b014c543801f1c9a28b200fca8f07d22a5c0d289d1003e2a1c22f81e1153a078e8d1805283c306944e8873100e2004c36e8a9706921b5c516809300ce1a1c54a401f803e0d1454e401f803e06940d481e1151e2a5c33a89d10de601c465693af15220e5422f844a83c301c437981a9152e1b2c00f8467145a4a5c3ed87e10f5e1c64403809307be2a4416292b91a5e3524922920b0ae21e9437792fe803f078454e81e3003d07860d289d100e2078c54b8a950dae229c3ee90d9068e014c0f08a2c803f06944e880710de62a5c36b88a70fb61f443d78a9508be080444b809307be2a44162951126c234bc6a4839909ee01cc97f801f0fe9078e1f48a8e83c306941b889d0834b07240d28a930e621bcc03880bf05fa0c9c53e805303c228b41a18a8727ca1db43f184512961078611c81a515261cc405f832714fa04d41a981c900e21bcc10486d7029a02c411a8a9d01261b740338a9508a2420a0d2c1a503932a5c0d4c3e90125069639888bf06ea1bcc03886d704120e0c54880b10b0245420c7c5f100a5039e07080a71a56039a02fc05f0711052e18d805282733ad43e690148267111c211402180423c54096900282570ac402941279c52386c8af8e1c8203196c043c92300a5018e09c8597239217e2029c10100c60fa4043812700a605340998589063e29ca029c08700c6014c57b812b02730fa4362412b8db2018c099812704760f8c1f48ae315f60c2c5398581060e)) (q (ReplayFast.packedGroup 6 0x23b4049400d81c227fc36b8077013e483a000c037002a07040d48001083a003426187e10e321f6c3d78035003e02ec04089351266295400b8b6d009a281c04b8b6525ce22fc07f8375202235248298df916b5025e3f08719015a201c3ed87d1194e11ac04b85870cbe159429d85370192218205dc001001a06a400a81c1083a130c3f08719003e00dc05d8a4d009a27fc11b800d01c200dc00a81c116a64d840788d2e819b0e6403a80cc8177196c00a81c10352000420e84c30fba02ae3f988b500a5013603b819d031a08ba01bc015038206a4000841d001a130c3ee90d90fb61f4401a850b0a0e16dc90c818507ee1e7497385af00c500060d0800d002a070400f80bb006e1e343c3850b0a0e12ec3ef87db0fc21f043d787d1100e010c049804d07be1a742c0839711a214dc02a80ab019e1cdc38880011c9d033e1fd85e5084d02ae01b8093003e00540e081a10176142c006850709761f6c3d787d1009a0f7c34e83990fc2201c0218d690b02234429b827b0156466c1fd905f1c6d02ae0c583430d6901368ec81cd23b60f7c34e4037812600dc05d8015006a007c02694b10fc21c640e080b126c2492c03580c3140d00de00f8035017600540068037012602ac05883df16a502aea5887e10e3200a4925806b018627fa01bc0bb002a07040498015003e00d410494b10fc21c6405687db0fa206841ef80cf015207340e880ab0162466c0ee8913006e27ec42986a9018500dea5887df0e46082403b815918a600dc07286f0819f52c43f087190fb61f443d78209034200a4926924b00d601d4061886713f6112ca888d2f1a920e64066c2611955030e015886c8177003400a81c1028e0204104921d0fc21c6404983df032a02c49b0822f00d602dc1a184bf01cd010e29d85710b5100be24982c8801b005401780c3001a16dc1a181e30d69003602a8043003e01dc00a800d038206a405d80d101a502ee0218015005e003403580bb026e106c05880cc818700bc021806b002a007c2858a55002e01dc05d8a06805f0054006802f038249340e691c4805f0684049805507be037a006c00d00a9005e0e080810a162b548d894b0801b00540e080d50086005c017846701260f7c0068137019e2922006c093002a07040d480d5083a010c00b84c30fba436400f806f04f600bc04e80eb01ae030c04081ad00a6183c00686f70f2a1d5c1398fa91f4e519c1e1847e81d703540758017013a024c1ef8043035210740178467002a070400f810916b6160494895111972157c905853b20cd04261ef8015038206a420e84c30fc2201c3ee87f321b2010c00f801700de03c465c85871a5e15fc4898917250615f485c80530c1e179c8a240f1806a01ac00f853304ce041c193839320a6258200bc1a9083a005400f81470b6e024c1ef801681d708dc0d480d5083a09ec0218467002a070400f84c30fb61ebc06f80770196271450380b713f6476ca888d49072a32bc9058d2f21961e944fa87991a6e1a0c39e8bc281bf06a420e8015003e051c2db80178d3a1604a88801726810356021806b08ce00540e081a9003e068405d80d5105a1e343c381470a160d0c35a83510cba024c1ef80010d3a1c2426185812a221bac3cb87db285a0e1c2b8856f24161ebc29b873909be0f2a06ac1a1005e119c0e08077016e033c069c23713f5033e1048581252254441bc920a817700d40d488530056016c12d832710da4c4c8f6828b007a3dc42944043802a070405d9361008608dc0ca4043803e005402180bb019e07049b094b100521f7c0e887230126124c1ef82c913f6189402940cf83824d84066c237149102ee02185b70326024c249827500c637dc00f80a300c2027e18c80528087024c00a80430a1603543f08807028e06a43eb801f00aa0f7c34e85812a22234400bc1470a6e142c2b8827b01aa1f7c3b2878d002e1ad469b8053052a17c408a82d304c60b4200bd0cb1782005c0ff4043802a07049b08093008601361ef8b5a808706a43eb8015003e0704049936109861f8438c80d3039a201c1ef819522ce01342c39283084a010a026c4c30fc21c6406981cd22ce4d8404983df122606540ee80cf013e02ac056853b00860dcc3c581090dd1010e0c7842d0063045402940178bca42b200ac1a9002a1f5c0758543006a01345aa80b1002e2dcc36e802d068a014c59883510306183439487af073e024c6a4812911da0dd4a4e8b6723ea2d7a00bc053009a00540d4801f019a00c458b8301002d00c606680bb002a06a40268b550fae150c01a801f0c3200c481791eb027a45e406f853304ce098c32790e90bba1c5c3b2804281bf18648f5823323f60a5407586cb0b021f5c2a1866d0f560e5440988090e36437c3b890e919d24b240358ad116620e4c2d182ad01c500c630c8b5f01d61b2c5aa85810a86018401c810700ee28048f58177221a04f48bc83930a6615542a7866d034a1eac1ca8431102600c43bd921916cd033605d8015035201345aa87d701d6150c01a801f019a4a248478375052a06946a48d4b0a66099c13287b30c9e1d942ee82ce819b10bc05d80350352150c075804d16aa189c00f8b170602018401c810700ee119450087cf117e1e441ba9053034a4cb477240bb835203ac365804d16aa00543eb8543006a007c17e80bb14020c9c00b92e7117e) (ReplayFast.packedGroup 6 0x18f45198a8b021a05140a7810680a301340298001062a01841a4807100a2054408689090e0901461a4804d00a6000418a83a2809b000402691c913ad01361f489d2807707a4384403780da0442019c029039e2acc02981bf0686345408e4029804600dc0198055037206fca4a800100a61acc014803b008737e401e403b836606e402a805b00460a1465f858d0292010a014c037006606fc1c583c5000206e4a4a805b105a008c1a48055036600ec36383630f06201c35886b300a60e4427681a102f6153c313825300520a1439a94c30b1a010e3ec8065021e0c4c0f7402984f60a2c0f5844d02f2041c0288519037a07bc0148f44807719344728613054d00ce011854f0d660e2c02a8033293a1cd48d340338aaa008c01b8391020a00ec02a80a100020e2c359854f0a6600cc1ef80430fde05543f886c706c61e043c287830ed21cbc403804d078a47244b88001052a014c1a582ad03be07e44b48b9d24fa2c82026c02302aa1b1c35987f1000204140818533072a0f0c02680fd279235848e4805900c604440b8916f01b5018e530916f167d01665d2851b0cda01a2026cbb91b020f02021c4eb0ada0f0c153403b80aa0e2c1f4803380660e4400080370206008c2aa853309da00ec01e868f002613bc05c81550c26156c029813900860c344f786c51d5e080c4b48a9f063e19da021c10510a644345f1403b806603146fc83e3072200dc276800100461acc082854f0aaa014c09c803b29864e542c682c7221a02fc5f183130cf20b743f886130ab642444f7403b800218648fd85c9057900ce01186b3020a00dc0798033007603146fc83e30d861b7402182ed0b1a0d2c156833b0fde1f641d88217004a12944804043806e03cc15794c3068642fa01dc03d0d1e13bc43840338066038c34785d2806f008c095838b0286306a01ac96304861872018d2630b1900be8df8aaa8053023c13b8d6909a215842b18f211bd6099489b401f878a02248b2803a802f4d1c35b40159bf2079a006c07100024da44138d491555000600a8017006a0004006802f0062007c014918f0fb61f443d784510412070401b8a4b16ca06140804037a5ce22fc14883f706ea35245ad9219149100a600f8015002e06a401a8001001a00bc018918f0fb61f443d7845f012607cc50389c507be48648d583f71a920dd4a73401f802a005c01a8001001a00bc018918f0fc2201c38c87db0fa21ebc228845f012608240e0801f034200a4503886707be46ac6a482c51a5e491487480cd257100a61a180290d362cb41488058806308240e0845f08a202dc05392e7117e0a441fb8375032a130405887db0fc2229438c818521d204dc03584be805f005400b8209001a07040008035005e020422f8451016e029c45f829106ea065426080b1280a1f7435180aa805f0054000800d012600dc00b8209038200d422884c10fb61f843d78719006200bc11b804c806f005400b8209001a07040008035006e117c2288a0709822d9411b87db117e045c5ad4037802a005c0068001006a007c8c787db0fc21ebc38c803108a208dc01b8a490086292a026cb5316ba010e0268d48806f11448c787e1100e010c38c87dd21b21f6c3d787df0f82070403192e7117e0fdc1ba8d49122600dc02986a30b0e196432b85f1022a16ac29b842b09920582031c20916a243a46a49237299901661188b2d009b0dd445f4037831e4a1a018c0010126005400b83df23561604a298015002e082400681c109821f6c3d7801f015a06a400081f3085e024c1ef91ab237e49146978d49241614dc837837e802f000400a801708a2164200bc035002a000400b800d0a1607040d4801f08be018c14888bf0d3a0dd401e81470b02141c3c3878d005e10742db90fd23524cfc8a887db0ae215bc29b81cd01661ebc1e594cf0df21ccc32b8086802f005c2db800d0a16196c00a8001006a00c43bb803708be018a01bc34300b6083435a94ff00a64a342e64031828e1f8c3bd90fd03861af4236802980b600ac07d4017801a142c32d8467028e000400a8035047e0fdc22f879d25ce018a006c015069200342db834500a61ad40c181470dae0a4a006c035069200b436e8001002a06a40068029002e0382014c02d0dba00a452688ed08be11444e28a4b052200f2014c6d7012600b436e88ed068a014c02c8292801b00d41a48001002a06a420e8053068a119c22f800d231e1f6c3ee877121b24a8401b400d868a064448680b6800306a40008349083a005400681470b6e4e941a287dd00a61ad486c8942801b06a40008349083a0054006801f006200a425e87dd21b24a840294029826e2214a58802908360d143ed807500de29143b887d10d3647c41fe872c806300c40494037948a2714946890d148100c60008015069200341ef80b1032a292436b8031129900360008035005a1b7400680370162005c5a94037801a00d400081a90692107401686dd002a007c01b804d11da00f2026c0e1149a2d4c36b94b124360d14486844b0fb6014c5978059162a32bc3b88334801b000401a8015003e00340268037806e03844ff80770051013601686dd002e0384a588345052224343ef8053165e2d744758b14801b00d40008015003e02bc0068037159e24346fc81870a520f0c0494037805a1b7400b400d83a200b436e800d002f))) (q (q (ReplayFast.packedGroup 6 0x511c116873b0e8241cc387806104264cbc00180470092012c103839f02fa0244344839307be0a140f34091806e4b840038c15088a4b4405281a31d11022e00384471f420b047ca4083811208a401b92e1002e05041b9800100aa1e2c189827b20e6020c8004089806e098c132827e810f1294009849e81074c5c7cf4081800e3f9415c8fc080db001c158802300d901e67cd93171fc900ce02980331a0a001c01b86648067014c00380330d42341491f4033800e341481f4021800e00dc03c8d92801709540298007006e239c6828ea502a6002a007c00f04ae058a007c0372375002e01b90291bda1a847bb4007800e03cc01b800b038e065c02a800f0c0242d49f383290656139488a868921ce0a243608392801f002c02a800701e6065c01b82e505c637e4007805b068616341978d1502fe0a2427286c10355003e003800b00aa000417e805302060a54090802f02d60c9c3c0876505a2003c0e78d15080e0d14144854d0336007e1f48bda801f001c005805505c637e41ea800f006e0e4c00f83451a2a05fc913401f85fa014c0818295000200bc3c0876505a20484193816b05c60b9402a80f3038e00dc6028225051215340cd84c51b75006e009803c8017001c02980010016413c30090b509ca137400d802911f5006e32783172035002e02a8001000e00dc079801b050a1b0c10c82ed05de1b1c2c681210d4a09440fb83630f021d940058029025e066a005c00702420f54007805302060a5400f819b068a002a00fc0010c9e02fc2ee831305a1006e01b801f006604847be801a803f00dc1c980371b323d4c006801b85161afc8f5400b806e014c681834b20a242c45738c250916007a003c021018e17ec0038021006e067c1c990e5000a01542e786450c7e002c9fa85d706de006c4b58388801700840038645006e067c1c990e5000a015413d800105fa031c193800d108651346cd93170eae1e4ca33945d1a2e02041a18c990016076c2bd8db7016902069a7817f27e1001e0108023006e05dc0298001001a0504003801680fb00dc7298d850d4238c2003c037069e0c4c13f800704ca40040458f9e80e700dc78390ef1ed90086039802100a602042998055000209ec1a7807d1a0a095c15d80828103008403980370726439403e8d0504ca095c0404083810622ec7058e8101da39c2041c2cb1c6a3e4c0458f4c810300dc00484251cfd01f601b80d880e70084029807302f60204041800d029a084c75280471b3a01f2041c05300e600dc1c9827d21ca1a8403e408180a601cc132825700aa09f415d807d9eee0b2c73b4073806e36441658dec804301cc682943f006e135c15a802104ca001c1658e4b19de022c7d0407380a60ad409694fa80c336146f593171b8d005e01b801680a30b2c6754037806e014403882fd00024cd43c0881d0db20154006816700d601842ee806500e61cc4195840f11ea487c8558603015218d412784530eb501ce0288055006e00340308065004605b402986270ae600b4015834b09fa10e41448c010bae341403e82bf00e501860288037001a05b4029838d01ed0146035806100a601d401b80bf00a101f67df8e3b063a3d4203ac317000101ce7088eb9063a39da036c5fd1f6901a61f4805c80c72f243a7405d883a086a028c00d006f00dc000806b00c20c4c029403780a200dc02cc05d081e016202ec05502da0bf42b993e70bae10e41448c0101b901460298055006e059c0b682fd00d60144031802300ba087490f80a900da000402a803b04f6093c034405d806e05bc0b6805129fe018c02e806f8df617ea01dce8d007609642e2406d90963d647e94069a62e1d5c38787ca80cb020c37d828508721aa427e834a80c700dc02cc16d05fa0372028c03702da0bf406e8037009b0cac0158085005a191402a816702da05bc1a5824d09fa00141a08d371aba10e435d80bd189e0f04026948b06ae1282026c16f292a0f1401e403b9e8609647cb403780a601ac051806106260002017c35d266a07c2006c04d00e20004101800d0076016401791d10f06201c313807107d2227445083e3006e2a7a017c051005e2aa201dc03b00b300341f4874e80770034026873100760fa402883e300aa09ec1a18aa9000201c49f78783100e1e143db871b0efa0c8c101877100e2000436c88a1113a2a7c54480b10b0246fc874811125723a9c1d380910abe14e403e860523e2488a01dc051005e2aa402680010e6200bc0ad830a805f0fa4006c051009a00340178abf000228cc8ef87850e5e014c810810d11c22adc1a587810eca34dc14a85f105a100be000820300e200ec01790bd23a100ee8c38000805f3a542ed400d809a068402c805100c601944ed83df104e01c400086d9049601cc8b288a9115a080c8e88783100e1e143db834f001a2aac017849b1d4e04442c08cab0ae201b4288803a805f01c4017863c80cb0164028804d1206189c0388001040647443c1880707be019455f863d115a22a401b8aaa80cb01c410191d10f0a1f8c36c88a680c70134000831500a5016600091c915450146026801300a2014c0008349062a0c2c2a98aa280a30d24026805300020c5403886d900261e849ff87850fc6014419788a70dba004c0338001146612d455b4051868a01340298001062a004c3d0807127fe1e141a4806100a2) (ReplayFast.packedGroup 6 0xb32003c0070012007c00b8120803f0154142821f065e0cac3fe816505d6309491d84c50335002602a8285043e001c00f8031001218fc0168c010ad60cfc1c986750ce6414c29782e91036131c0fa4031a1ca0e4a004c00300aa09ec0048052803f087c0038cb106561d741758c2512e1001e001805305fa000402a802f04f61e043a68765000e007c08182cd05aa0a542e080170062003200fc00300a6001c0c382fd000200bc3c0876500aa0a1413d821f002e0ca4171861905d2002c2ee864505aa01bc1f49032802f0c9c5d8400780060bf4000802f0f021d943a6878500aa0a1413d834f00a632c4197832b029a04f4175801702061a241668edb02fa17742e084f9003e10740188731000e33640198c6b1e3500ce03f885501961452018c00309da08cc134826b00623ccc20f8f208063000c2ee84f900420d94996878b0f1e20040af8537024e42b420f8ef68043000c78e401f8026007a00bc05306560bac658805504f6087c23e800b80060026013890504824c5c3ab879328ce2332003c0031b56369c3148dae8007014c00180070012008c099813902f60104355808b28ce023c2b08d690f1642440d090730cf2015c02a40098012014c0018d0500c2015413d80490001002600b800380a6001c02a80210012000c19783290c82192400581bf00624b141748032801700240108121000701540018007071e05ac00590110c5a00cc009949500da0cf2019c0030085002e0b2816b071e067c02a80070656090c01a84d90016004c1a58d37001e0c440cc83bf010e026471e400f8696487c672828c80170cac02a8043050a087c09782eb00950026010805504f6002c1138229000e0024019832f065218fc090803105d2003a004c0210002002c17e8033065e0ca48ba89f126261864416850506ba1e14397810300aa09ec001800700120ba40188be310b60c2a019c2fd0002008402d802f0f0a1cbc001800b0206015413d822704520c2c00781fd050a216c34440218042067c0274021801600ec01e81a100160ca401b804500aa09ec00180070d8a00cc142824705d21ed4637844102320084132807708b23f2a010c939004100f6023832f005a000c0038037069634dc0438ed104ca40cc6ca403b8016011c003803723da444401d802d202200ac02a8007006e2f8c35d8bb1051500ee01b800b008e47b402a8007065604f490f821f05d611f2019c227000e00dca26884303aa00ea005c053001a00cc005853300b601c417e80010db24cd43c18807007a16b42bd80518d821ea4033403d80e20bf400593350f06201c3c0881d0db214cc39885ef2689002e01b800d0066000c0b5805b000e01541c980512022414c6fc803d001600b4255949480db34dc043400b806e0e4c00680072022414c0a6800a80a300dc001839306ea000403882fd065601441f18a9f1c2a1d3a028c00302323cda019c033033e014c027c05504f6013a019c0370066003402884b31cf50146001800d006e00f41c9838320a60c9c79b4003800601440148061002f020ca1f801680c302fc006405180060144003803700a60184036805504f6047c039802302661aac09c808b011a1062039c3df00e501b6001805100a602240368061000e00dc02d910d00aa42fc843908f09d204f42e58ae7025e2f8a039c007006e0e4c335812480c300dc0398095083e14c2028c0031a0a015413d800100a6012618b80811c864eb487c807880070124029805504f6000c0cf86410c9215542a7804f00c20ca40288579050a0a1c650858d05ba019e337834a80a30184194805300aa000c0cf800700a20124320853300020bf485582fb025207ac145857b07d220b41ae80b50f021c8c0de916510e605a2030c3df0092000c1f4803704b6014c02a827b033e013c0038061067a34dc33786c11dae43849e640618a9e15543248641000e019c16e82f7004b0e2c012400380aa09ec02480530006089c114803700c200b4322863f07260fa41ef800f050a0a1c829822b18020c9c174806f06861abc2b4847b08ed01be10b923a801f00dc6cd800f289a228c421406180aa09ec0298007006e011c004866b07260f7c843944b064e0ba401881208093014c02a832b065e09ec09e8049033e0e3c027816b00c204bc142828705d648ec1f4819a80c3014c02a827b0092067c0278243039e0cbc1c7832b027a0b5c00182270452001c01b8005243e23d4855805d03ca02f435c8be3225e19e4a7983c100c20dcc3c5878f20c220040378257048a368a037c03700de518c2098f8080df35cc6b78f4880c3001c01b8eff0582475a027c00700a2090448288bb058203b47064049865e0cac09e8055000e00dc024839307be013c02ed21f0182079a027c24700dd0126197803707d20cac09e805504f6000c029804700b605ac1c983df00120a14143821905d608ac18880490097066c91d4049868a30947494009806e366ca26884301da0022023c007006e1e7c13281ae8007014c0038037001a34140a6800303b2404413d80c325c2011ca2383e9072608b41ef90530e76002c03e9073005a017411e932f1d4a02747a392d11ee9000e68280530006011e006814d000e00dc0cf817b2472084c027838b1f75000e006814d00aa000403887310da20bf41af877d006e4b84195813d069e09ec6828053000e)) (q (ReplayFast.packedGroup 5 0xc385809a8013000c003870b0012026c00080710db2028c02a806b05fa019400280628013001c05180590006001c17e8001005e1e043a6806b04d208cc00280530e1600fc051816700aa0024026801b001d001e00580070022006400e801f06864d4200fc011000e00cc00c825300160d2400e8d1702762b9a00ec0030066143400e8f090806007c07f883c803f00cc09d801d8006094c57384e5225e20f200cc011001613b40298007003a189c00f803307d20bf401885dd00320a542e7802705660d0c8624027800606f40f986d924ce20c200cc00b0022001c019813b000e0044005801d006218fc1a48d17008a00cc573801905420ca200fc003004d00762768033006a0ffc1298123065a0b5ca2383e90a1a007c1b9801d204a20cc78490ab080603fa01ac3ff0063000c04d401d80063cc46d382df1dd1002e1c990eb04f6414c174800700a600440198349065e0f7c11590e50236087c2c686af0686002c600847b06b500460018393003a00c401a8627002213b40f680279e623ba479d85131e35004601a8031003a0e4c003801304221b941f192cb0556009c12981b521a2345c97480112531009e029802702261b1201ac01d065d00c61c9800720a6046c174858d000e00741a4832f0726046c10f80310006414c174811b191207b4797403184221b941f18521188e08aa00ec00700b603e48f68031003900ce06184cd220e21b200ec055003a0922018c20d00b605cc09e80e9210d009e00194471afa362c72d8e6d1cd6382473182df28cd00260018027119a2414120800928ce19e43c5834b20e64c4200fc0031b423c6c78f8ee118d6088200bc0031e5d0026466890528060902003c00700a60bf40048103002e000c02a8001005e1e043b282cd05aa0a542ee931313e20a2c0f28be30dba01ec65b8392802f002408180550002001c02982fd065e0cac0b280031bf200bc3c08765059a0a5402e83928013000c00b805504f60024003805305fa007c006944d1086366c98b87570f26519ca19401f8006000401787810eca01546fc91ed0516166c98992f30bba1a5410a82cf052a25c200bc00300a61d7417e8001083a074c3c08765065e0cac09e91ed00aa001c145921f0d7e0a5416785dd002e0d142ea8a26802f17741a593d30a1a0a62004c00300aa0004003805305fa00bc3c087650012040c16a82cd0bba0a5400f832f02ca005a00fc187262627c4146828a802f015419588f5229a003a004c007001236ec006400980060bf4000802f0f021d9402a800700a647b4888828b0d7e1aec00485dd059e0a5447a818717c5002600186bf05fa4c4c47a82951fda) (q (ReplayFast.packedGroup 4 0x5ec17e8533034e0004276800300b606cc0df834303720ca4197800d25960b5c2a7882d00420d741b987810f161d348308013048a08cc002817f00be002a001c01900060484003864102060bf40298001005e1e043b28011052a155402882f701ea005c3448bb9001e0d14a3b8186801f040c000802f0f021d940088295000e0d2c69b80248007006408182fd00a6001c000802f0f021d940088295033e0cac0e7800f215644bc001400f8206000401787810eca003c3a68533046604bc0098ac48033001c0cf80308007000c41e40178512015200ac0031e29004e001826a8023000c166400f80060b52005c0031e49001e00580070072014c007800106260182007c0530016001c03a80388017002c0298003288e001c000805500c209ec0a083130d6e3c540778ef48017014c00394470013000c0008055062e09ec78a8ef51c3e03bc785400780060024003870b014605bc0748085106a026c01591068013000c00380a302de0154000806b00a60bf401787810eca0024007800b0bba01941678005052a0044016806880230cac47a910721561ac426584b7002d003e00182fd000e000401787810eca1d34029870b014605bc074816700aa01ac1348233001617741678295009a15cc00a9289001e487c88380130152005c12786988017) (ReplayFast.packedGroup 1 0xe0e440298007000200a403a8015004633540044001800e0e4400c8007033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30941 : (runProg 6 (evenMask 217) (s30941,get4 s30941 0) p30941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h42 h46 h84 h86 h88 h90 h94 h96 h98 h100 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R Z7685 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z5008 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,(R Z6054 u70 70),Z2109,Z2109⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6880 u46 46),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z172,Z4142,Z172,Z172⟩,⟨(R Z1153 u24 24),(R Z5243 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2341,(R (R Z6215 u82 82) u108 108),Z2341,Z2341⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7066 u118 118),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z455,Z4456,Z455,Z455⟩,⟨Z1396,(R (R Z5556 u38 38) u90 90),Z1396,Z1396⟩,⟨(R u49 Z2547 49),(R Z6547 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z7222 u82 82) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z620 15),Z4764,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1791,(R Z5793 u38 38),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z6715 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R Z7386 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R (R Z7762 u98 98) u108 108),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5047,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2151 42),(R Z6091 u70 70),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3062 127),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4219 u38 38) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1248,(R (R Z5279 u38 38) u84 84),Z1248,Z1248⟩,⟨(R Z2397 u106 106),Z6270,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3237 63),Z7109,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4539 u96 96),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1412,Z5628,Z1412,Z1412⟩,⟨(R u113 Z2622 113),(R Z6568 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z671,(R Z4853 u96 96),Z671,Z671⟩,⟨(R Z1894 u38 38),Z5832,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R (R Z6754 u82 82) u98 98),Z2859,Z2859⟩,⟨Z3651,(R Z7433 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3919 u90 90),(R Z7847 u108 108),(R u1 Z45 1)⟩,⟨Z940,(R Z5116 u96 96),Z940,Z940⟩,⟨Z2230,Z6136,Z2230,Z2230⟩,⟨Z3106,(R Z6970 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),Z4350,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R Z5310 u84 84),Z1297,Z1297⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6330 u85 85) u108 108),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3258 127),(R Z7158 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4600 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1499 u85 85),Z5702,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2668 u36 36),Z6628,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,(R (R Z7292 u82 82) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z719 u70 70),Z4900,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1923,(R Z5964 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6778,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3710,(R (R Z7595 u98 98) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,Z5168,Z984,Z984⟩,⟨(R u42 Z2258 42),(R Z6170 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3137 63),(R Z7041 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4390 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1366,(R (R Z5510 u90 90) u96 96),Z1366,Z1366⟩,⟨(R u113 Z2529 113),(R Z6455 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z591,Z4704,Z591,Z591⟩,⟨(R Z1629 u30 30),(R Z5740 u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2707 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7337,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z746 79),(R Z4966 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2060 104),(R Z6012 u108 108),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u42 Z2968 42),(R Z6827 u118 118),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3761,(R (R Z7648 u46 46) u98 98),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R Z7740 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z5021 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R (R Z6064 u70 70) u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4154 u38 38),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z5249 u38 38) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2345,(R (R Z6226 u82 82) u118 118),Z2345,Z2345⟩,⟨Z3209,(R (R Z7072 u85 85) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u42 Z466 42),(R Z4478 u38 38),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1400,(R Z5565 u90 90),Z1400,Z1400⟩,⟨(R u49 Z2551 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z7226 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z631 15),(R Z4778 u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1817,(R Z5805 u38 38),Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R (R Z6729 u70 70) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3620,(R Z7391 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7767 u98 98),(R u65 Z32 65)⟩,⟨Z879,Z5054,Z879,Z879⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z6100 u70 70),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3085,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4237 u84 84),Z300,Z300⟩,⟨Z1259,(R (R Z5284 u38 38) u84 84),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6278 u46 46),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3242 63),(R Z7114 u46 46),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z512,(R Z4543 u96 96),Z512,Z512⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5654 u38 38) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6583 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z7278 u82 82) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z693 u46 46),(R Z4857 u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1900,Z5857,Z1900,Z1900⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6760 u46 46) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3666,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,(R Z5140 u96 96),Z961,Z961⟩,⟨(R Z2237 u108 108),Z6147,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R Z6979 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨Z1304,(R Z5423 u90 90),Z1304,Z1304⟩,⟨Z2496,(R Z6410 u98 98),Z2496,Z2496⟩,⟨(R u63 Z3265 63),(R (R Z7163 u46 46) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4607 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5721 u38 38) u96 96),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2673 u36 36),(R Z6660 u46 46),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3505,(R Z7299 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),Z4917,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨(R u113 Z2940 113),(R Z6785 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R (R Z7623 u46 46) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),(R (R Z5211 u84 84) u96 96),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2316 u46 46),(R Z6182 u82 82),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3153 127),(R (R Z7049 u46 46) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4406 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,(R (R Z5521 u90 90) u96 96),Z1375,Z1375⟩,⟨(R u113 Z2533 113),(R Z6476 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R Z7183 u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z602,Z4716,Z602,Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5744 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6692 u46 46),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7341 u118 118),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z4975 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6024 u118 118),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u42 Z2977 42),(R Z6845 u98 98),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3765,(R Z7655 u108 108),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R Z7754 u98 98) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z5026 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,(R Z6079 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6891 u70 70) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4199 u84 84) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5260 u84 84) u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2382,(R Z6232 u82 82),Z2382,Z2382⟩,⟨(R u94 Z3216 94),Z7095,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4520 u38 38) u96 96),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1404,(R Z5589 u38 38),Z1404,Z1404⟩,⟨(R u49 Z2597 49),(R Z6558 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R (R Z7234 u46 46) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4815 u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5812 u38 38),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2840 127),(R Z6738 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7396,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7815 u118 118),(R u1 Z37 1)⟩,⟨(R Z889 u22 22),(R Z5065 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2191,(R Z6112 u85 85),Z2191,Z2191⟩,⟨Z3092,(R (R Z6922 u70 70) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z309 15),(R Z4242 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R Z5300 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6288 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7128 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4547 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z5659 u96 96),Z1447,Z1447⟩,⟨Z2645,(R Z6594 u118 118),Z2645,Z2645⟩,⟨Z3458,(R (R Z7284 u82 82) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4872 u38 38),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,⟨(R u104 Z2891 104),(R Z6764 u85 85),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3682,(R Z7573 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4006 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z967 u84 84),(R Z5145 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2243 42),(R Z6155 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3122 u108 108),(R (R (R Z6997 u46 46) u70 70) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4374 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1311 u30 30),(R Z5460 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2514 49),(R Z6430 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7167 u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z580,(R Z4618 u38 38),Z580,Z580⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5726 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2684,Z6670,Z2684,Z2684⟩,⟨Z3519,(R Z7322 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4926 u84 84) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2004 104),(R Z5991 u98 98),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z6809,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3733,(R (R Z7628 u46 46) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z149,Z4098,Z149,Z149⟩,⟨Z1038,(R (R (R Z5224 u84 84) u90 90) u96 96),Z1038,Z1038⟩,⟨Z2326,(R (R Z6194 u82 82) u98 98),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7053 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4420 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,(R (R Z5537 u90 90) u96 96),Z1387,Z1387⟩,⟨(R u113 Z2537 113),Z6491,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7187 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z612,(R Z4737 u90 90),Z612,Z612⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R Z6702 u118 118),Z2764,Z2764⟩,⟨Z3589,(R (R Z7358 u46 46) u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),(R Z4982 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6030 u70 70),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u42 Z2984 42),Z6860,(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3773,Z7675,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R Z7758 u98 98),(R u65 Z24 65)⟩,⟨Z811,Z5043,Z811,Z811⟩,⟨(R u42 Z2144 42),(R (R Z6084 u70 70) u108 108),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3051 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4210 u84 84) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1239,(R (R Z5265 u84 84) u96 96),Z1239,Z1239⟩,⟨Z2389,Z6248,Z2389,Z2389⟩,⟨(R u63 Z3232 63),Z7104,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z486,(R Z4524 u96 96),Z486,Z486⟩,⟨Z1408,(R Z5605 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2608 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R (R Z7251 u82 82) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),(R Z4827 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,(R Z5816 u38 38),Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R Z6748 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7422 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R Z7839 u46 46),(R u1 Z41 1)⟩,⟨Z924,(R (R Z5104 u90 90) u96 96),Z924,Z924⟩,⟨Z2211,(R Z6130 u98 98),Z2211,Z2211⟩,⟨Z3096,(R Z6959 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z331 79),(R Z4326 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,(R Z5304 u84 84),Z1290,Z1290⟩,⟨Z2454,(R (R Z6310 u85 85) u98 98),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z7134 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4590 u38 38),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1471 u30 30),(R Z5675 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2658,Z6608,Z2658,Z2658⟩,⟨Z3467,(R (R (R Z7288 u46 46) u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z709 94),Z4879,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1918,(R Z5954 u70 70),Z1918,Z1918⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6774 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3688,Z7577,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z974,(R Z5159 u38 38),Z974,Z974⟩,⟨Z2249,(R Z6163 u118 118),Z2249,Z2249⟩,⟨(R u63 Z3126 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4385 u38 38) u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1343,(R Z5477 u38 38),Z1343,Z1343⟩,⟨(R u113 Z2525 113),Z6445,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R Z7172 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z587,Z4678,Z587,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5730 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),(R Z6679 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3525,(R Z7330 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R Z4934 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2010 104),Z5998,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),(R Z6819 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3756,(R Z7643 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4116,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),(R (R Z5232 u84 84) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2330,(R Z6200 u82 82),Z2330,Z2330⟩,⟨Z3177,Z7062,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z4438,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5541 u90 90) u96 96),Z1392,Z1392⟩,⟨(R u49 Z2543 49),(R Z6536 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7199 u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z616 u108 108),(R Z4751 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1786 u36 36),(R Z5752 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6711 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3596,Z7374,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5003 u38 38) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2084 42),(R (R Z6035 u70 70) u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3013 u90 90),(R Z6875 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3795,(R (R Z7680 u108 108) u118 118),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R Z7687 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z5009 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2121,(R Z6055 u70 70),Z2121,Z2121⟩,⟨Z3018,(R Z6881 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u100 Z176 100),(R Z4146 u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1154 u24 24),(R Z5244 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2342,(R (R Z6216 u82 82) u108 108),Z2342,Z2342⟩,⟨(R (R Z3201 u30 30) u46 46),Z7067,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z459,Z4458,Z459,Z459⟩,⟨Z1397,(R (R Z5557 u38 38) u90 90),Z1397,Z1397⟩,⟨(R u49 Z2548 49),(R Z6548 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R (R Z7223 u46 46) u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z621 15),Z4765,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1796 100),(R Z5794 u38 38),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),(R Z6719 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7387,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R (R Z7763 u46 46) u98 98),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5051,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2152 42),(R (R Z6095 u70 70) u118 118),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3063 127),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4220 u38 38) u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1251,(R (R Z5281 u38 38) u84 84),Z1251,Z1251⟩,⟨Z2398,Z6272,Z2398,Z2398⟩,⟨(R u63 Z3238 63),Z7110,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4540 u96 96),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1413,Z5643,Z1413,Z1413⟩,⟨(R u113 Z2623 113),Z6571,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R (R Z7256 u82 82) u98 98),Z3434,Z3434⟩⟩,⟨⟨Z676,(R Z4854 u96 96),Z676,Z676⟩,⟨(R Z1896 u38 38),Z5833,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,(R Z6755 u82 82),Z2860,Z2860⟩,⟨Z3661,(R (R Z7447 u85 85) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3939 u38 38),(R (R Z7848 u108 108) u118 118),(R u65 Z63 65)⟩,⟨Z941,(R Z5118 u38 38),Z941,Z941⟩,⟨Z2231,Z6139,Z2231,Z2231⟩,⟨Z3108,(R (R Z6972 u70 70) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z344 79),Z4356,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z5311 u84 84),Z1298,Z1298⟩,⟨(R Z2479 u40 40),(R (R Z6336 u46 46) u85 85),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7159 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4602 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5717 u38 38) u96 96),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2669,(R Z6654 u108 108),Z2669,Z2669⟩,⟨Z3496,(R Z7294 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),Z4906,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1952 104),Z5966,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u49 Z2927 49),(R Z6780 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3712,(R Z7596 u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z5179,Z985,Z985⟩,⟨Z2261,(R Z6172 u82 82),Z2261,Z2261⟩,⟨(R u63 Z3140 63),(R (R Z7043 u82 82) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4392 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R (R Z5512 u38 38) u90 90),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z6456 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7179 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z593,Z4710,Z593,Z593⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5741 u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2713 49),(R Z6685 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3559,(R Z7338 u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4968 u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6014 u46 46),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2969,Z6828,Z2969,Z2969⟩,⟨Z3762,(R Z7649 u98 98),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R (R Z7743 u98 98) u108 108),(R u1 Z16 1)⟩,⟨(R u15 Z768 15),(R Z5023 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R Z6067 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3030 63),(R Z6885 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z194,(R Z4155 u38 38),Z194,Z194⟩,⟨(R Z1181 u85 85),(R Z5254 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2347,(R (R Z6228 u82 82) u118 118),Z2347,Z2347⟩,⟨(R u94 Z3210 94),(R (R Z7077 u85 85) u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z4517 u38 38) u96 96),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1401,(R Z5573 u90 90),Z1401,Z1401⟩,⟨(R u113 Z2569 113),(R (R Z6554 u46 46) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,(R (R Z7228 u82 82) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z634 15),(R Z4780 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5807 u38 38),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2826 63),(R Z6731 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R Z7392 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R (R Z7768 u98 98) u118 118),(R u65 Z34 65)⟩,⟨(R Z885 u22 22),(R (R Z5059 u84 84) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6104 u82 82),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z3086,(R (R Z6916 u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),(R Z4238 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1261,(R Z5288 u84 84),Z1261,Z1261⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6282,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z7115,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4544 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5655 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6584 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7279 u46 46) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4858 u96 96),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1905,Z5858,Z1905,Z1905⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6761 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3668,(R (R Z7482 u85 85) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z964 u84 84),(R Z5142 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2238 u108 108),Z6148,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3118 u108 108),(R Z6981 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z354,(R Z4370 u90 90),Z354,Z354⟩,⟨Z1308,(R Z5427 u90 90),Z1308,Z1308⟩,⟨(R Z2503 u108 108),(R Z6411 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),(R Z7164 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z562,(R Z4610 u38 38),Z562,Z562⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z5722 u38 38) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨Z2678,Z6664,Z2678,Z2678⟩,⟨Z3506,(R Z7304 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),Z4918,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1998 u40 40),Z5982,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2943 113),(R Z6790 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,(R Z7624 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4079 u96 96),Z141,Z141⟩,⟨(R Z992 u24 24),(R (R Z5213 u38 38) u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2317 u46 46),(R Z6184 u82 82),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3154 127),(R Z7050 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4408 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,(R (R (R Z5533 u38 38) u90 90) u96 96),Z1376,Z1376⟩,⟨(R u113 Z2534 113),Z6482,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7184 u46 46) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z603,Z4722,Z603,Z603⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5745 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6695 u46 46) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3577,Z7342,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z751 79),(R Z4976 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6026,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2978,(R (R Z6846 u98 98) u118 118),Z2978,Z2978⟩,⟨Z3767,(R Z7662 u108 108),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R (R Z7755 u46 46) u98 98),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R Z5027 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2138 42),(R Z6080 u70 70),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3045 127),(R (R Z6896 u70 70) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4200 u84 84) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5262 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2383,(R Z6234 u85 85),Z2383,Z2383⟩,⟨(R u94 Z3219 94),(R Z7097 u98 98),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4521 u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1405,(R (R Z5599 u38 38) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2598 49),(R Z6559 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z7235 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4817 u38 38) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5813 u38 38),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u127 Z2841 127),(R Z6743 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,(R Z7397 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R (R Z7833 u46 46) u108 108),(R u1 Z38 1)⟩,⟨Z917,(R Z5069 u84 84),Z917,Z917⟩,⟨Z2197,Z6120,Z2197,Z2197⟩,⟨Z3093,(R Z6929 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z315 15),(R Z4314 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),(R Z5301 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6290,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7131 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4549 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,(R Z5660 u96 96),Z1465,Z1465⟩,⟨Z2647,(R Z6596 u118 118),Z2647,Z2647⟩,⟨Z3460,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u94 Z703 94),(R Z4873 u38 38),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1912,Z5870,Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z6766,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3683,(R Z7574 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4007 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z969,(R Z5146 u96 96),Z969,Z969⟩,⟨(R u42 Z2245 42),(R Z6156 u46 46),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3123 u108 108),(R (R Z6998 u70 70) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4377 u90 90) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1313 u30 30),(R Z5462 u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u49 Z2515 49),(R Z6432 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R Z7169 u46 46),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z581,Z4634,Z581,Z581⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5727 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2685 100),Z6672,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3521,(R Z7327 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4928 u38 38) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2006 104),(R Z5992 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),(R Z6813 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3735,(R Z7630 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z152,Z4100,Z152,Z152⟩,⟨(R Z1044 u22 22),(R (R (R Z5226 u38 38) u84 84) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2327,(R (R Z6195 u82 82) u98 98),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z7055,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5538 u90 90) u96 96),Z1388,Z1388⟩,⟨(R u113 Z2538 113),Z6492,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7189 u82 82) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z613 u108 108),(R Z4740 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5749 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6706,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,(R Z7359 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),Z4989,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6031 u70 70),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2992,(R Z6861 u118 118),Z2992,Z2992⟩,⟨Z3774,Z7677,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R (R (R Z7759 u46 46) u98 98) u108 108),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5044,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2145 42),(R (R Z6086 u46 46) u70 70),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z4211 u84 84) u96 96),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1241,(R (R Z5266 u84 84) u96 96),Z1241,Z1241⟩,⟨Z2390,(R Z6254 u98 98),Z2390,Z2390⟩,⟨(R u63 Z3233 63),(R Z7105 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z496,(R Z4530 u96 96),Z496,Z496⟩,⟨Z1409,(R Z5606 u96 96),Z1409,Z1409⟩,⟨(R u49 Z2609 49),(R (R Z6564 u98 98) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R Z4838 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1887,Z5823,Z1887,Z1887⟩,⟨(R u127 Z2850 127),(R (R Z6749 u82 82) u85 85),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3645,(R (R Z7424 u85 85) u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7842 u118 118),(R u1 Z42 1)⟩,⟨Z934,(R (R Z5106 u38 38) u90 90),Z934,Z934⟩,⟨Z2212,(R Z6131 u98 98),Z2212,Z2212⟩,⟨Z3097,(R (R Z6961 u70 70) u98 98),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),(R Z4336 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R Z5307 u84 84),Z1291,Z1291⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z6311 u85 85) u98 98),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3254 127),(R (R Z7135 u98 98) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4591 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1479 94),(R Z5676 u38 38),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2660,(R Z6611 u108 108),Z2660,Z2660⟩,⟨Z3488,(R (R Z7289 u46 46) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z710,Z4890,Z710,Z710⟩,⟨Z1919,(R Z5955 u70 70),Z1919,Z1919⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6775 u46 46),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3697,(R Z7588 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,(R Z5161 u38 38),Z978,Z978⟩,⟨Z2252,(R Z6164 u118 118),Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R Z7037 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4386 u38 38) u90 90),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1356,Z5484,Z1356,Z1356⟩,⟨(R u113 Z2526 113),Z6447,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R (R Z7173 u82 82) u85 85),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z588,Z4680,Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5731 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6680 u108 108),Z2700,Z2700⟩,⟨Z3536,Z7331,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z4935 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z6006,Z2015,Z2015⟩,⟨Z2961,Z6823,Z2961,Z2961⟩,⟨Z3758,(R Z7644 u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4130,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,(R (R Z5234 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2338,(R Z6202 u82 82),Z2338,Z2338⟩,⟨Z3182,(R Z7063 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),Z4448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5551 u38 38) u90 90),Z1393,Z1393⟩,⟨(R u49 Z2544 49),(R Z6539 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z7201 u82 82) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z617 u108 108),(R Z4754 u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1787 u36 36),(R Z5790 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R Z6712 u118 118),Z2806,Z2806⟩,⟨Z3613,Z7376,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z5004 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2089 42),(R Z6038 u70 70),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6876 u108 108) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3799,(R Z7681 u108 108),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R Z7733 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5010 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2125,(R (R Z6062 u70 70) u98 98),Z2125,Z2125⟩,⟨(R u63 Z3019 63),Z6882,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4147 u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u88 Z1161 88),(R Z5245 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2343,(R (R Z6220 u46 46) u82 82),Z2343,Z2343⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z7069 u85 85),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u42 Z463 42),Z4462,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1398,(R (R Z5558 u38 38) u90 90),Z1398,Z1398⟩,⟨(R u49 Z2549 49),(R (R Z6550 u98 98) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,(R Z7224 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4773 u84 84) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1799 100),(R Z5795 u38 38),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2820 63),(R (R Z6721 u70 70) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3618,(R Z7389 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R (R Z7765 u46 46) u98 98),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5052,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2156 42),(R Z6098 u70 70),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3068,(R (R (R Z6913 u46 46) u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4224 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1254,(R (R Z5282 u38 38) u84 84),Z1254,Z1254⟩,⟨(R Z2399 u106 106),(R Z6274 u108 108),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3239 63),Z7112,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4541 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1414,Z5647,Z1414,Z1414⟩,⟨(R u113 Z2624 113),Z6579,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,(R (R Z7261 u46 46) u82 82),Z3436,Z3436⟩⟩,⟨⟨Z682,(R Z4855 u96 96),Z682,Z682⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨Z2870,(R Z6756 u82 82),Z2870,Z2870⟩,⟨Z3663,(R (R (R Z7448 u85 85) u98 98) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3976,(R Z7852 u118 118),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z943,(R Z5127 u96 96),Z943,Z943⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨Z3110,(R (R Z6977 u70 70) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),Z4358,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1302,(R Z5312 u84 84),Z1302,Z1302⟩,⟨(R u104 Z2494 104),(R Z6338 u85 85),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3263 127),Z7160,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4605 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5719 u38 38) u96 96),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2670 u36 36),(R Z6655 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,(R Z7295 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),(R Z4910 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5968,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6781 u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3715,(R Z7601 u46 46),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4066 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,Z5187,Z986,Z986⟩,⟨(R Z2267 u36 36),(R (R Z6174 u82 82) u85 85),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3151 127),(R Z7047 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4398 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z5517 u90 90),Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R Z7180 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z594,Z4712,Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6686 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3566,(R Z7339 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4970 u38 38) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6018,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u42 Z2971 42),(R Z6840 u98 98),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3763,(R (R Z7650 u98 98) u118 118),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7745 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z5024 u38 38),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2133 u106 106),(R Z6068 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6888 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4156 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5255 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2377,(R Z6230 u82 82),Z2377,Z2377⟩,⟨(R u94 Z3213 94),(R Z7079 u85 85),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z471,(R (R Z4518 u38 38) u96 96),Z471,Z471⟩,⟨Z1402,(R Z5581 u90 90),Z1402,Z1402⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6555 u46 46) u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3375,(R Z7232 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z4781 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5808 u38 38),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,(R Z7394 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7793 u46 46),Z35⟩,⟨(R Z887 u22 22),(R (R Z5062 u84 84) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u42 Z2162 42) u46 46),Z6106,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨Z3087,(R Z6919 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z305 15),(R Z4239 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1274,(R Z5289 u84 84),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6284,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7116 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4545 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5657 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z6587 u46 46),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7282 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4868 u38 38),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1906,Z5859,Z1906,Z1906⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6762 u82 82) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3670,(R (R Z7486 u85 85) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),(R Z5143 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2240 u108 108),(R Z6151 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6995 u70 70) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z364,(R Z4371 u90 90),Z364,Z364⟩,⟨(R Z1309 u30 30),(R (R Z5455 u38 38) u96 96),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u49 Z2509 49),(R Z6412 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z565,(R Z4612 u38 38),Z565,Z565⟩,⟨Z1553,(R (R Z5723 u38 38) u96 96),Z1553,Z1553⟩,⟨(R u100 Z2679 100),(R Z6667 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3510,(R Z7306 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4923 u84 84) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2001 u40 40),Z5984,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z6791 u85 85) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3725,(R Z7626 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z146,(R Z4086 u38 38),Z146,Z146⟩,⟨(R Z995 u24 24),(R Z5218 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2318 u46 46),(R Z6186 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3162 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5534 u90 90) u96 96),Z1381,Z1381⟩,⟨(R u113 Z2535 113),(R Z6488 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7185 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z605,Z4732,Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6699 u46 46),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3578,(R Z7356 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),(R Z4977 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6027,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u42 Z2979 42),(R Z6847 u98 98),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3769,(R Z7673 u108 108),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7756 u98 98),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),(R Z5028 u38 38),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2139 42),(R (R Z6082 u70 70) u108 108),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3049 127),(R Z6898 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4204 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z5263 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2384,Z6242,Z2384,Z2384⟩,⟨(R u94 Z3222 94),Z7101,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4522 u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1406,(R Z5603 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2606 49),(R Z6560 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,(R (R Z7236 u82 82) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),(R Z4820 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R Z5814 u38 38),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6744 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,(R Z7411 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R (R Z7835 u108 108) u118 118),(R u1 Z39 1)⟩,⟨Z922,(R Z5070 u84 84),Z922,Z922⟩,⟨Z2203,Z6121,Z2203,Z2203⟩,⟨Z3094,(R Z6931 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4318,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z5302 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6291,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7132 u98 98) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4551 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1468 u30 30),(R Z5661 u96 96),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2652,Z6599,Z2652,Z2652⟩,⟨Z3462,(R (R Z7286 u82 82) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z704,(R Z4874 u38 38),Z704,Z704⟩,⟨Z1913,(R Z5887 u82 82),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6767,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3684,Z7575,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4008 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z972,(R Z5147 u96 96),Z972,Z972⟩,⟨(R u42 Z2246 42),Z6158,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3124,(R (R Z7030 u70 70) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4378 u90 90) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1314 u30 30),(R Z5463 u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2522 49),Z6438,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),(R Z7170 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z585,Z4636,Z585,Z585⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5728 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2687 100),(R (R Z6675 u46 46) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3522,(R Z7328 u46 46),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z739 15),(R Z4931 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2007 104),Z5994,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),(R Z6814 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3739,Z7631,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z153,Z4106,Z153,Z153⟩,⟨(R Z1045 u22 22),(R (R Z5229 u84 84) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2328,(R (R Z6196 u82 82) u98 98),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7056,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4426 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5539 u90 90) u96 96),Z1389,Z1389⟩,⟨(R u113 Z2540 113),(R Z6534 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R (R Z7190 u82 82) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R Z614 u108 108),(R Z4742 u38 38),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1765,(R Z5750 u96 96),Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),Z6707,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,(R (R Z7360 u98 98) u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z757 79),(R Z4991 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2080 104),(R Z6032 u70 70),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3002,(R Z6870 u46 46),Z3002,Z3002⟩,⟨Z3793,(R (R Z7678 u46 46) u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7760 u98 98) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5045,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2146 42),(R (R Z6087 u46 46) u70 70),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3057 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z249,(R (R Z4217 u38 38) u84 84),Z249,Z249⟩,⟨Z1242,(R (R Z5267 u84 84) u96 96),Z1242,Z1242⟩,⟨(R Z2395 u106 106),(R Z6255 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3234 63),Z7106,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4537 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1410,(R Z5621 u38 38),Z1410,Z1410⟩,⟨(R u49 Z2610 49),(R Z6566 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R (R (R Z7253 u46 46) u82 82) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4850 u38 38) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1892 u38 38),Z5824,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6751 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3647,(R (R Z7429 u85 85) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R (R Z7845 u46 46) u108 108),(R u1 Z43 1)⟩,⟨Z935,(R Z5111 u90 90),Z935,Z935⟩,⟨Z2214,(R Z6132 u98 98),Z2214,Z2214⟩,⟨Z3099,(R (R Z6967 u46 46) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),Z4340,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R Z5308 u84 84),Z1292,Z1292⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z6312 u85 85) u98 98),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u127 Z3256 127),(R Z7136 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4592 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1480 94),(R Z5677 u38 38),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2662,(R Z6623 u118 118),Z2662,Z2662⟩,⟨Z3489,(R (R Z7290 u82 82) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z713 94),Z4892,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1920,Z5960,Z1920,Z1920⟩,⟨Z2912,Z6776,Z2912,Z2912⟩,⟨Z3707,(R (R Z7592 u98 98) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R Z5162 u38 38),Z979,Z979⟩,⟨(R u42 Z2254 42),Z6166,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3128 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4387 u38 38) u90 90),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1362,Z5486,Z1362,Z1362⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7175 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z589,Z4688,Z589,Z589⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5738 u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2705 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3538,(R Z7333 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z744 79),(R Z4936 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨Z2965,(R Z6824 u108 108),Z2965,Z2965⟩,⟨Z3759,(R Z7646 u98 98),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4134 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1141,(R (R Z5236 u84 84) u96 96),Z1141,Z1141⟩,⟨Z2339,(R Z6212 u82 82),Z2339,Z2339⟩,⟨(R Z3198 u46 46),(R Z7064 u46 46),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z450 65),Z4450,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5553 u38 38) u90 90),Z1394,Z1394⟩,⟨(R u49 Z2545 49),(R Z6540 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z7215 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z4757 u96 96),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5791 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6713 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3614,(R Z7383 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),(R Z5006 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2090 42),(R Z6040 u70 70),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6877 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3800,(R Z7682 u46 46),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z7735 u98 98),(R u1 Z11 1)⟩,⟨(R u15 Z766 15),(R Z5011 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R (R Z6063 u70 70) u98 98),Z2128,Z2128⟩,⟨(R u63 Z3024 63),(R Z6883 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4153 u38 38),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u88 Z1162 88),(R (R Z5247 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2344,(R Z6222 u82 82),Z2344,Z2344⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7070 u85 85),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z465,Z4466,Z465,Z465⟩,⟨Z1399,(R Z5562 u90 90),Z1399,Z1399⟩,⟨(R u49 Z2550 49),(R (R Z6551 u98 98) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R (R Z7225 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4775 u38 38) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1800 100),(R Z5803 u38 38),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2821 63),(R Z6728 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3619,(R (R Z7390 u108 108) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7766 u98 98) u118 118),(R u65 Z31 65)⟩,⟨Z878,Z5053,Z878,Z878⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6099 u70 70),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z3071,(R (R Z6914 u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4232 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1257,(R (R Z5283 u38 38) u84 84),Z1257,Z1257⟩,⟨(R Z2400 u106 106),(R Z6276 u108 108),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3241 63),(R Z7113 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4542 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1430,Z5648,Z1430,Z1430⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z7269 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z692 u30 30),(R Z4856 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1899,Z5853,Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R (R Z6759 u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3665,(R (R (R Z7479 u46 46) u85 85) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u84 84),Z88,Z88⟩,⟨Z960,(R (R Z5139 u38 38) u96 96),Z960,Z960⟩,⟨(R Z2236 u108 108),Z6146,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3112,(R (R Z6978 u46 46) u70 70),Z3112,Z3112⟩⟩,⟨⟨Z349,Z4362,Z349,Z349⟩,⟨Z1303,(R Z5418 u90 90),Z1303,Z1303⟩,⟨(R u104 Z2495 104),Z6404,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z556 79),(R Z4606 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1536 94),(R (R Z5720 u38 38) u96 96),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2671 u36 36),(R Z6656 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3500,(R (R Z7297 u85 85) u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),(R Z4912 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,(R Z5970 u85 85),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R Z6783 u85 85) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4077 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,Z5189,Z990,Z990⟩,⟨Z2295,(R (R Z6176 u82 82) u85 85),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4400 u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1371,(R Z5519 u90 90),Z1371,Z1371⟩,⟨(R u113 Z2532 113),(R Z6474 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u96 96),(R Z7182 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z599,Z4714,Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6688 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7340,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z4973 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6022 u118 118),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2972,(R (R Z6843 u98 98) u108 108),Z2972,Z2972⟩,⟨Z3764,(R Z7651 u98 98),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R Z7746 u98 98) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z5025 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2134 u106 106),(R Z6071 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6889 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2378,(R Z6231 u82 82),Z2378,Z2378⟩,⟨Z3215,(R Z7081 u85 85),Z3215,Z3215⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4519 u38 38) u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1403,(R Z5582 u90 90),Z1403,Z1403⟩,⟨Z2594,(R (R Z6556 u46 46) u98 98),Z2594,Z2594⟩,⟨Z3378,(R (R Z7233 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),(R Z4783 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1854 100),(R Z5811 u38 38),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2837 127),Z6736,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,(R Z7395 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7811 u108 108),(R u1 Z36 1)⟩,⟨Z888,(R (R Z5064 u38 38) u84 84),Z888,Z888⟩,⟨Z2189,Z6108,Z2189,Z2189⟩,⟨Z3091,(R Z6920 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R Z4240 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z5299 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6286 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z7117,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4546 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5658 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R Z6588 u46 46),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R (R (R Z7283 u46 46) u82 82) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4870 u38 38),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1907,Z5864,Z1907,Z1907⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6763 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,(R Z7568 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4005 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z5144 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2241,(R Z6152 u108 108),Z2241,Z2241⟩,⟨(R Z3121 u108 108),(R (R (R Z6996 u70 70) u98 98) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4372 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1310 u30 30),(R Z5459 u96 96),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z7166 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z574,(R Z4614 u38 38),Z574,Z574⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5724 u38 38) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2681 100),(R Z6668 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3517,Z7320,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),(R Z4924 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2002 u40 40),(R Z5990 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6808 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3729,(R Z7627 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z147,(R Z4088 u38 38),Z147,Z147⟩,⟨Z1037,(R (R Z5222 u84 84) u90 90),Z1037,Z1037⟩,⟨(R Z2319 u46 46),(R Z6188 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3163 127),(R Z7052 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4418 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5536 u90 90) u96 96),Z1382,Z1382⟩,⟨(R u113 Z2536 113),Z6489,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7186 u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z608,Z4733,Z608,Z608⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,(R Z6700 u46 46),Z2755,Z2755⟩,⟨Z3579,(R (R Z7357 u98 98) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z753 79),(R Z4980 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6028,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u42 Z2981 42),Z6855,(R u42 Z2981 42),(R u42 Z2981 42)⟩,⟨Z3771,(R Z7674 u46 46),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R (R Z7757 u98 98) u118 118),(R u65 Z23 65)⟩,⟨(R Z810 u96 96),Z5032,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u42 Z2140 42),(R (R Z6083 u70 70) u108 108),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3050 127),(R Z6900 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4209 u84 84) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5264 u84 84) u96 96),Z1236,Z1236⟩,⟨Z2388,Z6246,Z2388,Z2388⟩,⟨(R Z3224 u118 118),(R Z7102 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4523 u96 96),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1407,(R Z5604 u96 96),Z1407,Z1407⟩,⟨(R u49 Z2607 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,(R Z7237 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z657 79),(R Z4822 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,(R Z5815 u38 38),Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z6747,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,(R Z7420 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7836 u108 108),(R u1 Z40 1)⟩,⟨Z923,(R Z5088 u90 90),Z923,Z923⟩,⟨Z2210,Z6124,Z2210,Z2210⟩,⟨Z3095,(R (R (R Z6941 u70 70) u85 85) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z328 79),Z4322,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R Z5303 u84 84),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6292,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7133 u46 46) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z536,(R Z4589 u38 38),Z536,Z536⟩,⟨(R Z1470 u30 30),(R Z5672 u38 38),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2654,Z6600,Z2654,Z2654⟩,⟨Z3465,(R (R Z7287 u46 46) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z707 94),(R Z4875 u38 38),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1917,(R Z5935 u108 108),Z1917,Z1917⟩,⟨(R u88 Z2903 88),(R Z6769 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3686,(R Z7576 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,(R Z5157 u38 38),Z973,Z973⟩,⟨Z2248,Z6160,Z2248,Z2248⟩,⟨(R u63 Z3125 63),(R (R Z7033 u46 46) u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4379 u90 90) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1341,(R Z5475 u38 38),Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z6444 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z7171,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z586,Z4642,Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5729 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2690 100),(R (R Z6676 u46 46) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3524,Z7329,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),(R Z4933 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2009 104),Z5996,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3741,(R Z7632 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,Z4108,Z158,Z158⟩,⟨(R Z1046 u22 22),(R (R Z5231 u84 84) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2329,(R Z6198 u82 82),Z2329,Z2329⟩,⟨Z3175,(R Z7058 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),(R Z4434 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5540 u90 90) u96 96),Z1390,Z1390⟩,⟨(R u49 Z2542 49),(R Z6535 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z615 u108 108),Z4747,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1783,(R Z5751 u96 96),Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),Z6708,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3595,(R Z7361 u98 98),Z3595,Z3595⟩⟩,⟨⟨Z758,(R Z4993 u38 38),Z758,Z758⟩,⟨Z2083,(R (R Z6034 u70 70) u82 82),Z2083,Z2083⟩,⟨(R Z3012 u106 106),(R (R Z6874 u46 46) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3794,(R Z7679 u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R (R Z7761 u98 98) u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5046,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2150 42),(R Z6090 u70 70),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3061 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z258,(R (R Z4218 u38 38) u84 84),Z258,Z258⟩,⟨Z1247,(R (R Z5277 u38 38) u84 84),Z1247,Z1247⟩,⟨(R Z2396 u106 106),(R Z6256 u98 98),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7108 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4538 u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1411,(R Z5623 u38 38),Z1411,Z1411⟩,⟨(R u113 Z2621 113),(R Z6567 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3427,(R (R Z7254 u82 82) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z669,(R Z4851 u96 96),Z669,Z669⟩,⟨(R Z1893 u38 38),Z5828,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,(R Z6752 u82 82),Z2855,Z2855⟩,⟨Z3649,(R Z7431 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R (R Z7846 u108 108) u118 118),(R u1 Z44 1)⟩,⟨Z936,(R Z5112 u90 90),Z936,Z936⟩,⟨Z2229,Z6135,Z2229,Z2229⟩,⟨Z3101,(R Z6968 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4346,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,(R Z5309 u84 84),Z1296,Z1296⟩,⟨(R Z2477 u46 46),(R Z6314 u85 85),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3257 127),(R Z7147 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4598 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1483 94),Z5683,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2665,Z6627,Z2665,Z2665⟩,⟨Z3491,(R Z7291 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u94 Z716 94),Z4899,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1922,(R Z5962 u82 82),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z6777 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3708,(R Z7594 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,(R Z5163 u38 38),Z980,Z980⟩,⟨(R u42 Z2255 42),Z6168,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3136 63),(R Z7040 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z406,(R (R Z4388 u38 38) u90 90),Z406,Z406⟩,⟨Z1364,(R Z5509 u90 90),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R Z6454 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z7176 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z590,Z4696,Z590,Z590⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5739 u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2706 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,Z7334,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z745 79),(R Z4952 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6011 u108 108),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2966,Z6826,Z2966,Z2966⟩,⟨Z3760,(R (R Z7647 u98 98) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4138,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z5238 u38 38) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2340,(R (R Z6214 u82 82) u108 108),Z2340,Z2340⟩,⟨(R Z3199 u30 30),Z7065,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4454,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R Z5555 u38 38) u90 90),Z1395,Z1395⟩,⟨(R u49 Z2546 49),(R Z6546 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R (R Z7217 u82 82) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z619 15),(R Z4759 u38 38),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R Z5792 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z6714 u70 70) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,(R Z7384 u46 46),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z762 15),(R Z5007 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2099,(R Z6050 u70 70),Z2099,Z2099⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6878 u46 46),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3810,(R Z7684 u46 46),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30941 ok30941)
