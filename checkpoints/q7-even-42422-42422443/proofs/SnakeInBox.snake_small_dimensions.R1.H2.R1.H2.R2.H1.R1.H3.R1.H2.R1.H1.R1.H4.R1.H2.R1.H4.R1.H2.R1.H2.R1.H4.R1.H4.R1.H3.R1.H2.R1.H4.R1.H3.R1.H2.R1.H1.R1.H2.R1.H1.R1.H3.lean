import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s8756 : Store4 := (node (node (node (node (node (lf 155655) (lf 123155772080156) (lf 155655) (lf 155655)) (node (lf 1433745) (lf 837768494254080052) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 120952453382152) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846119099)) (node (node (lf 1319057) (lf 117660629778496) (lf 1319057) (lf 1319057)) (node (lf 33538661720085) (lf 134153237331976) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675162) (lf 134148203511828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8657969217)) (node (node (lf 221199) (lf 6715425576528734748700) (lf 221199) (lf 221199)) (node (lf 35738222026805) (lf 12818366500) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 101159767867448) (lf 1827023) (lf 1827023)) (lf 3260709)) (node (node (lf 15101075617) (lf 1134992876326420508) (lf 15101075617) (lf 15101075617)) (node (lf 11806492703664705601568) (lf 120959097602136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657395039200723052) (lf 3490145))) (node (node (node (lf 4765048839) (lf 589864) (lf 4765048839) (lf 4765048839)) (node (lf 102266796671155) (lf 8043645206227906461748) (lf 102266796671155) (lf 102266796671155)) (node (lf 2007251) (lf 990893079265738760) (lf 2007251) (lf 2007251)) (lf 139105067180253)) (node (node (lf 151736094466066) (lf 14362001484) (lf 151736094466066) (lf 151736094466066)) (node (lf 16376045746) (lf 12818366476) (lf 16376045746) (lf 16376045746)) (node (lf 68725718491165) (lf 5905891364) (lf 68725718491165) (lf 68725718491165)) (lf 2105569)) (node (node (lf 1564827) (lf 7600869292068403839004) (lf 1564827) (lf 1564827)) (node (lf 68723570860085) (lf 134153237332004) (lf 68723570860085) (lf 68723570860085)) (lf 942181) (lf 3473729)) (node (node (lf 10773348927599102173218) (lf 864790088797028392) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12027664485213765386246) (lf 115454223941640) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7852679219) (lf 3457393))) (node (node (node (lf 1188989886728839174) (lf 100067638165556) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1482805) (lf 9298023806540972556346) (lf 1482805) (lf 1482805)) (node (lf 14899929298) (lf 945866977925742600) (lf 14899929298) (lf 14899929298)) (lf 1153060609606910172)) (node (node (lf 14698127515) (lf 138553498501216) (lf 14698127515) (lf 14698127515)) (node (lf 1515577) (lf 12818087956) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 101160975794212) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 1564815) (lf 9297969746852769595420) (lf 1564815) (lf 1564815)) (node (lf 68723839311901) (lf 134153237332006) (lf 68723839311901) (lf 68723839311901)) (lf 1941613) (lf 3260743)) (node (node (lf 22542605918217) (lf 105560632983592) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 115454224007176) (lf 59928551710733) (lf 59928551710733)) (lf 2072821) (lf 3342709))) (node (node (node (lf 13892722831) (lf 12080513076) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 12818104328) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 101158828146700) (lf 1794139) (lf 1794139)) (lf 2056383)) (node (node (lf 51131384569877) (lf 1008892084880736284) (lf 51131384569877) (lf 51131384569877)) (node (lf 35737953542185) (lf 12818513940) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 101160975794214) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 6510092321) (lf 9297996768450533867548) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 12818513980) (lf 1564859) (lf 1564859)) (lf 7584211023) (lf 3277139)) (node (node (lf 12483674283) (lf 1135030259721961512) (lf 12483674283) (lf 12483674283)) (node (lf 1687696) (lf 5905874952) (lf 1687696) (lf 1687696)) (lf 2105529) (lf 98966515908636)))) (node (node (node (node (lf 9518817198302440800262) (lf 12080021544) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1581201) (lf 9297996781644673400884) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 134148203528200) (lf 14698602707) (lf 14698602707)) (lf 138555311210682)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 12817956876) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718605901) (lf 97860561813524) (lf 68725718605901) (lf 68725718605901)) (lf 8657838145)) (node (node (lf 1319063) (lf 6862999529118679597084) (lf 1319063) (lf 1319063)) (node (lf 35738222026781) (lf 115461539381284) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 945857082320977976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309861)) (node (node (lf 303139) (lf 864786790262095912) (lf 303139) (lf 303139)) (node (lf 11806492703664705568800) (lf 134153237332056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 202318730371182) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 14362001448) (lf 40134926016521) (lf 40134926016521)) (node (lf 12215287987) (lf 864790092018352180) (lf 12215287987) (lf 12215287987)) (node (lf 2007261) (lf 115454224334856) (lf 2007261) (lf 2007261)) (lf 141304224653533)) (node (node (lf 1243022086335799314) (lf 15033172044) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 16376070325) (lf 115461539381260) (lf 16376070325) (lf 16376070325)) (node (lf 15101305051) (lf 120952453382180) (lf 15101305051) (lf 15101305051)) (lf 17248821441)) (node (node (lf 1826971) (lf 8043591149838238384156) (lf 1826971) (lf 1826971)) (node (lf 68723570860061) (lf 105015306240038) (lf 68723570860061) (lf 68723570860061)) (lf 7852630117) (lf 3506497)) (node (node (lf 1315106070263537698) (lf 1135006070465789992) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933166964745) (lf 134148203315208) (lf 48933166964745) (lf 48933166964745)) (lf 7718199347) (lf 3482023))) (node (node (node (lf 2885787659) (lf 105565196386356) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579237) (lf 1135030259721961544) (lf 31339638579237) (lf 31339638579237)) (node (lf 122060220809366) (lf 1098989367538040840) (lf 122060220809366) (lf 122060220809366)) (lf 1056879)) (node (node (lf 14698373275) (lf 810733698323644444) (lf 14698373275) (lf 14698373275)) (node (lf 35737953558581) (lf 12818104340) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 990893079265738788) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 8191210140627507527822) (lf 6863008536317934354460) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570810909) (lf 105014769680426) (lf 68723570810909) (lf 68723570810909)) (lf 68727060930637) (lf 3342663)) (node (node (lf 31338833174537) (lf 1135012667535654952) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339945998) (lf 134148203380744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2007221) (lf 3187075))) (node (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 105015306240008) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 97859890610196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140754267390142)) (node (node (lf 10738704538) (lf 1134992876326158364) (lf 10738704538) (lf 10738704538)) (node (lf 105565532897460) (lf 12818104356) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843423) (lf 990893079265738790) (lf 1843423) (lf 1843423)) (lf 3178773)) (node (node (lf 10805813393) (lf 864776897878818844) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 115461539381318) (lf 1564855) (lf 1564855)) (lf 7584210991) (lf 3490139)) (node (node (lf 1933482) (lf 6863008549512073887796) (lf 1933482) (lf 1933482)) (node (lf 1835152) (lf 120952453365768) (lf 1835152) (lf 1835152)) (lf 17181868216) (lf 105563585773596)))) (node (node (node (node (lf 2617319431) (lf 12214255656) (lf 2617319431) (lf 2617319431)) (node (lf 12886327440) (lf 864790089602433076) (lf 12886327440) (lf 12886327440)) (node (lf 14631485651) (lf 101159096745992) (lf 14631485651) (lf 14631485651)) (lf 2072701)) (node (node (lf 5570207763) (lf 622664) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 12818087948) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057741) (lf 1098976173398310932) (lf 68725987057741) (lf 68725987057741)) (lf 2105597)) (node (node (lf 1319055) (lf 7084360458003596869660) (lf 1319055) (lf 1319055)) (node (lf 68723839311931) (lf 12818513956) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450662432) (lf 101160975827000) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326245)) (node (node (lf 352291) (lf 1008901980485435432) (lf 352291) (lf 352291)) (node (lf 581699) (lf 2416017416) (lf 581699) (lf 581699)) (lf 202318730371180) (lf 3342701))) (node (node (node (lf 1188972292932182022) (lf 15033172008) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12483723443) (lf 9298023803242437673012) (lf 12483723443) (lf 12483723443)) (node (lf 16376365266) (lf 134148203708424) (lf 16376365266) (lf 16376365266)) (lf 9445872513900345131228)) (node (node (lf 14362787991) (lf 138552827412566) (lf 14362787991) (lf 14362787991)) (node (lf 104465954169010) (lf 12818513932) (lf 104465954169010) (lf 104465954169010)) (node (lf 16980353243) (lf 97860561813540) (lf 16980353243) (lf 16980353243)) (lf 3162371)) (node (node (lf 1237135) (lf 8264952078723155656732) (lf 1237135) (lf 1237135)) (node (lf 35738221977629) (lf 105015708942374) (lf 35738221977629) (lf 35738221977629)) (lf 7852564517) (lf 3522881)) (node (node (lf 30239724216359) (lf 105558217064488) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 2416082952) (lf 50033081294923) (lf 50033081294923)) (lf 1675403390463279156) (lf 3506545))) (node (node (node (lf 5033271307) (lf 12080185396) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834789) (lf 12817891336) (lf 33538661834789) (lf 33538661834789)) (node (lf 14899929238) (lf 1062964968028782600) (lf 14899929238) (lf 14899929238)) (lf 2105595)) (node (node (lf 33537050976269) (lf 837755296490520604) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 12818366484) (lf 31339772813353) (lf 31339772813353)) (node (lf 794719) (lf 134148203708452) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 4362346525) (lf 7084387479601361141788) (lf 4362346525) (lf 4362346525)) (node (lf 532543) (lf 1098983323848310826) (lf 532543) (lf 532543)) (lf 13429788191944845590604) (lf 3490127)) (node (node (lf 31338833158153) (lf 123151745384488) (lf 31338833158153) (lf 31338833158153)) (node (lf 122059683872910) (lf 4026826760) (lf 122059683872910) (lf 122059683872910)) (lf 2105589) (lf 3219847))) (node (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 105015708942344) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 101158828146708) (lf 138003407855819) (lf 138003407855819)) (lf 8658067569)) (node (node (lf 120957017759898) (lf 6641611578635998052380) (lf 120957017759898) (lf 120957017759898)) (node (lf 33539064487979) (lf 105015306240036) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 828760191998033970) (lf 1827035) (lf 1827035)) (lf 3277077)) (node (node (lf 15100813469) (lf 9298023790048298139676) (lf 15100813469) (lf 15100813469)) (node (lf 1564847) (lf 115461539430482) (lf 1564847) (lf 1564847)) (lf 1657395039200723052) (lf 3318163)) (node (node (lf 104465350082702) (lf 7084369478396991160372) (lf 104465350082702) (lf 104465350082702)) (node (lf 1728595) (lf 134148203511816) (lf 1728595) (lf 1728595)) (lf 8389615707) (lf 10469572636)))) (node (node (node (node (lf 4764803079) (lf 12885426216) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 7600923348458071916596) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 101160975794184) (lf 1810643) (lf 1810643)) (lf 68727329366077)) (node (node (lf 5570453523) (lf 14362001480) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 105015306240012) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555702301) (lf 134148203708436) (lf 53332555702301) (lf 53332555702301)) (lf 17249050849)) (node (node (lf 1564833) (lf 810733699934355484) (lf 1564833) (lf 1564833)) (node (lf 33539064504349) (lf 120959097602084) (lf 33539064504349) (lf 33539064504349)) (lf 1153045214564941984) (lf 3350935)) (node (node (lf 1315079681179164706) (lf 819754091852234792) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 680003) (lf 97859890413576) (lf 680003) (lf 680003)) (lf 7852679251) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 123156980039726) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12483739827) (lf 864793390553235514) (lf 12483739827) (lf 12483739827)) (node (lf 48934106587207) (lf 134148203790344) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975708)) (node (node (lf 6107144219) (lf 15033303136) (lf 6107144219) (lf 6107144219)) (node (lf 104465954168982) (lf 134153237331980) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832853149) (lf 1098976173398310948) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 1564823) (lf 810733702350274588) (lf 1564823) (lf 1564823)) (node (lf 68723839311925) (lf 12818284582) (lf 68723839311925) (lf 68723839311925)) (lf 7315742795) (lf 3547567)) (node (node (lf 31338833174565) (lf 1008911876090232872) (lf 31338833174565) (lf 31338833174565)) (node (lf 1786059) (lf 4026695688) (lf 1786059) (lf 1786059)) (lf 13724936101522781798452) (lf 3539313))) (node (node (node (lf 1207006483456303114) (lf 12080218164) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 33538661834773) (lf 12818087944) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348809) (lf 1098993765584617480) (lf 53332287348809) (lf 53332287348809)) (lf 2105535)) (node (node (lf 51129237020685) (lf 864776894657396764) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558569) (lf 115461539381268) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 101159096746022) (lf 778331) (lf 778331)) (lf 3326217)) (node (node (lf 6509830173) (lf 837755300114546716) (lf 6509830173) (lf 6509830173)) (node (lf 1581247) (lf 105015306551346) (lf 1581247) (lf 1581247)) (lf 2064621) (lf 3162451)) (node (node (lf 12550791339) (lf 123152819290152) (lf 12550791339) (lf 12550791339)) (node (lf 1835214) (lf 4697915400) (lf 1835214) (lf 1835214)) (lf 2007225) (lf 98965710602256))) (node (node (node (lf 1187983) (lf 12885491776) (lf 1187983) (lf 1187983)) (node (lf 64324987412501) (lf 115461539381256) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 4026826772) (lf 138003407790235) (lf 138003407790235)) (lf 8657969249)) (node (node (lf 120957017759898) (lf 6862972507520915324956) (lf 120957017759898) (lf 120957017759898)) (node (lf 138001260109995) (lf 105015708942372) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 1098976173398392882) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 15100813457) (lf 1008892084880998428) (lf 15100813457) (lf 15100813457)) (node (lf 1581121) (lf 1098993770618060882) (lf 1581121) (lf 1581121)) (lf 202317723713644) (lf 3473761)) (node (node (lf 1581231) (lf 7084387492795500675124) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 5905891336) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980599003) (lf 117658213859356)))))
set_option maxRecDepth 524288 in
private def p8756 : Prog := (q (q (ReplayFast.packedGroup 6 0xa6c150809b052d004611c826504de09dc0ad8062800306d40008010812f053404e4095834e032201ec095010900ee05c81fc806f0b1c01b82b08073025c01d8039007902e6100811703fd025e01c8097007502de06180c7018902d607c81cb01ed02ce05f818280fb087c1118117044101d605a80b302d501ce085806080cb019407f401b803601f2037c07305f601bc180407380ea01cc19540b5816a084c05b821080cb032c032406982b601a204cc30900e20cea032c09905f100d603280348083092c1288249049e010412340b3840a02cc1034031806204bc02d40b5817202d410e40d982e2055a06ac12704c1011602280f4814303541154069824e01a204bc09704fd00be0178286807b028401e402f850a0a34017828881ab089408b822880ab015406a40d780ce035c039806f052d035e033829d00e20afa065c07500de0bfa063c125025208e2062c279020209ca061c275020209b2060c20d0182082a015c14d0055030608b8208814b0c641998037063900d601a80a5063d027604e81ae80b3046c02c40bd82360d32044c11b0335014e08d8052804f03ac08780bb0112009a05dc10f027d029619a809f0659012e024804a805f048c017406d82b601b201cc0df0071028e0bf80e881430304063409b813a05a204cc0730651025e065828c810f03dc07d8019803203d2036c1a102c500be076802e8097012c0cd4039810e01b201ac0390069025600d80f4810f034401d406d8076038c062406580ca028c01a406580ca0c8404c831a80cb025c052832e80b3062c0c4819a807b034c1484039813a028c0538322806b00d404d80a1067d00d619380950649005e16c804700920ae401a803d002e00e408582e0807b042c01e401780da019400b819901b2065c02380dd01ae08f41228087027a0644126815100b2068c061815b0271021e085803480db0ae405082c480cb00d408582b9002e0364023804901ae0b8401e8039007702ec07180c704a900d615c82e3014a00ec16282b905c602940cc8197030a063c01a810705b900ee15c801701b2011c02480d700760ab201ac1670069005e00b808f05ad00d60a681ab02dd005e043803505c2011c16c812105a602f406c804901ba0ae401e8039002e08fa01ac10b0151005e03380d901b608d40368252802700d400b400380ca004c001411b8276050407b405b80b600fa005c00b03ed04660d4813c81e706540bd4069833e01a2020c0ed02b206740a9812302fa05740f681b9038a046c02080f281ff0c1c19880710671015e07f805680c7068403181d480af015c111410180b2068c0a2834b032503860e680e081ff015c02a820081d304b40c640c98262063a063c0c701920972061c0c305160a3c063825a80af016402b81fa81c7030406680cf04b1030e071824f01860a02071c0cd0182095a030c06102c901ae0d681d280d3015c0ef80e880c705540e4402b814e01a2004c02b00120bb4012816705f20bd40d981bb028e03fc08782f6805700240718009005605340b3816c8057028c177400980120c4c17e82f3004a03bc08c802b028e04040a4806a80570bf41798025036e00aa004c2f3004a0bf40e78009005706ec01580350619002600a8063004a039c0048002839f0bcc17e81b781420c32035c06b061900261818009061d06ce0528035069101ae050803503ce01aa0d7c07100d10606011808f057905ae0c082668243036406e8078812303fc044c1af03a1019e1598121011202440f482bb00c60d1c168829905760224048806700ea05dc166412180460b2c047c0d901b6023a072c0dd01ae0212062c0c3050500ee01d80350177091412180c504a1001e00380e4812700a40ec8068804f05ac01380fe8113036406d809301120b2a049c2bb01b6035c04980bb059e036c06b827d01b209ec0238049018600ec12040bb81b6035c05d812082d305340b4816d82da06ae0f881b700d5048609080d7059a060610180b70425048615d81210596036c06b8093812602ec166412181b2036c0444033806606040904133834a05c40bd4111835205ea02ec13303520172081c1030221064e02c81ce8287069c0a14165835604f20b0c1b303c904d60d38134826f016409b4139827205820afc1650326057a0eac05501c3068407041cf8346038209bc1a3026d07360e381ee8397017c09e414380be04d209cc1390289017602e813c827307840f6413781c2072c0f080e8805f05f4017413582760772071c06303d500be09b802e80cf018c03340d581aa038a074c1350285039607280e880d3018c03440ff81ce03fa08dc137023503ce09c80f2838f073c0e641c583c607520dcc1e303b506de0e381c48367071c0dc41ad838e06da001c1f30005051e0f981d6800706b4001410181ce040209fc0e5036501f606e807c815b036c05640af81b602ba08ac13f0229044609f8110822704fc089413d8276051a090c13d024107760988146828b04d40a241b583ba06d20f5c025014e0d1c0f4c1d90051077e0ef815583d607a40b1414b829605521a6c179033500be017811a8697072c0f0c1e303c107d609e80d90302066a0d9c00901d1061e0fa81b282ab061c0aa406b80c601aa1a4c02500550d1e0a680a700d5079e01581d9838206f60f381bc81eb050407a41af835e0762070c0d501c1) (q (ReplayFast.packedGroup 4 0xfc01d80c1000a0152006c0d70002001c0278197008e0142003c197008e000409e801702120124072805b011e000c033804f022a018c01d80c1000b01c401b400380060aac1518023052a023c153806702120abc04f8029037a070404b82a48007005c07e8295009e044c15480eb021e089a000c10b020e005c000829505460abc15582a900460012000c107002e042c02a800100060ac416482c1030200160b380eb000d000e072810b020e005c02a800100ce001400e807100060ad407580bb00d6003a001c06701ca042c083805500e2005c00080e7000a0074012800d0362061c00181bf0056048416a400180ce0adc16182db05be01c4075814d014e000202ac009053d014600b813d02260302011c023011e0a9a003c10f0122001a00ac1a100a9004e078814f002a052c0b08012809b036402881a500b20224086817f020a03bc08a8043009a04f407a80f680a3066404e8095025a03bc02880f6800300ac04980010385017e02f812b023102ce059827304d6033411d405180a203d205cc0b90252049412f40b981aa0a4a013c345067a0c1419b8343004e0d02059c0b301a6034413440b38466033c11b409d832e06640c7406d81c201b2034c0b30111016602c81568097012c08f80ee8023004409b823704c609c4034826c80c7) (ReplayFast.packedGroup 3 0x8c0588007002e01ec00f818301de000403b8087015200d402e80090106006402082170432007400a4009806a02a40428061042a041c005801300120bac173809b05c9002e0058202803f07d403c808100fe03ec012812b023a0432006c021003e017c006804b010d00560af81ed03de06e40e38015005d009601e80f8804705dc00381a50046028c0774023810e050c09a804501f1007610c81530435004e1888317062a0bc41748013061500060008068802f000405e400f80020222006c00100a5001e0268156800b086c06881f8800700e4013400180ce013c0cb8047009200040018007001a05dc00b813d0226))) (q (ReplayFast.packedGroup 2 0x2b4016400b81f600c400a80130016004200ac1a50145004e05b800b815602ca004c00101ee03ec00c80ef00ca001607d8031020604cc06080a10076020c02b807d01020024005810b002603340558004802704dc107806d045d002601d8129001202e2005c06f01320292004c22d022e08c2000c17902ee) (q (ReplayFast.packedGroup 1 0x5cc08c81cb016a010c04280af003601dc045807500050016000800701f603dc00c80ef000a002404080830016042c084817502e6040c019800d011a) (ReplayFast.packedGroup 0 0x400281a9000601cc079800e8007000400281a900ba0444099810b0212))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8756 : (runProg 5 (evenMask 217) (s8756,get4 s8756 0) p8756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  intro h12 h76 h82 h84 h86 h88 h94 h98 h102 h104 h106 h108 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u116 (R u104 (R u98 Z1856 98) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u98 Z2570 98) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u104 (R u88 Z2904 88) 104) 116)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u66 := (R (R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102) u114 114)
  have u115 := (R (R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116) u120 120)
  have u124 := (R (R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116) u120 120)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u117 := (R u115 (R u113 Z2530 113) 115)
  have u121 := (R u115 (R u113 Z2531 113) 115)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u116 (R u115 (R u113 Z2621 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2623 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2624 113) 115) 116)
  have good : Claims4 f s8756 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4917 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5529 u120 120),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),(R (R Z6775 u68 68) u83 83),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5006 u12 12) u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1305,(R Z6026 u68 68),Z1305,Z1305⟩,⟨Z2344,(R (R Z7052 u74 74) u82 82),Z2344,Z2344⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z732 15),Z5102,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1501,(R (R Z6198 u82 82) u99 99),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7634 u94 94) u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3493⟩,⟨⟨(R u79 Z794 79),(R Z5156 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1630 u24 24),(R Z6674 u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R Z2883 u24 24) u40 40),Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4927 u12 12) u76 76) u84 84) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1283 u81 81) u121 121),Z5537,(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6825 u68 68),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3211⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u42 42),(R (R (R Z5023 u12 12) u76 76) u102 102),(R (R (R Z483 u2 2) u12 12) u42 42),(R (R (R Z483 u2 2) u12 12) u42 42)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z6066 u70 70) u99 99),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2368,(R (R (R Z7183 u82 82) u83 83) u108 108),Z2368,Z2368⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u79 Z749 79),Z5107,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1507,(R Z6230 u82 82),Z1507,Z1507⟩,(R u49 Z2511 49),Z3617⟩,⟨⟨(R Z888 u2 2),(R Z5224 u84 84),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1789 u51 51),(R (R Z6725 u68 68) u70 70),(R Z1789 u51 51),(R Z1789 u51 51)⟩,(R u49 Z2921 49),Z3829⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),(R (R Z4966 u12 12) u76 76),(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨Z1288,Z5662,Z1288,Z1288⟩,⟨(R (R (R Z2236 u99 99) u108 108) u123 123),(R Z6857 u68 68),(R (R (R Z2236 u99 99) u108 108) u123 123),(R (R (R Z2236 u99 99) u108 108) u123 123)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u79 Z648 79),(R (R Z5053 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1394,(R (R Z6102 u74 74) u82 82),Z1394,Z1394⟩,⟨(R u106 Z2386 106),(R (R Z7233 u82 82) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3351⟩,⟨⟨(R u79 Z754 79),Z5114,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1516,(R Z6290 u83 83),Z1516,Z1516⟩,Z2753,Z3647⟩,⟨⟨Z973,(R (R Z5265 u84 84) u120 120),Z973,Z973⟩,⟨Z1934,(R (R Z6742 u68 68) u74 74),Z1934,Z1934⟩,(R u124 (R u106 Z3003 106) 124),Z3849⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R (R Z4976 u12 12) u76 76) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,(R (R Z5966 u68 68) u83 83),Z1295,Z1295⟩,⟨Z2295,(R (R Z6905 u70 70) u82 82),Z2295,Z2295⟩,(R u127 Z3256 127)⟩,⟨⟨Z690,(R Z5069 u84 84),Z690,Z690⟩,⟨Z1405,(R (R Z6150 u74 74) u108 108),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7338 u83 83) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u15 Z768 15),Z5137,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6514 u94 94) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2814 63),Z3703⟩,⟨⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R Z5309 u84 84),(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z1075 u69 69) u81 81) u117 117)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R (R Z6759 u68 68) u82 82) u108 108),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,(R u124 (R u116 Z3115 116) 124),(R (R Z4907 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z4923 u12 12) u76 76) u84 84),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5531,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z6778 u68 68) u83 83),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z3175 u117 117) u121 121)⟩,⟨⟨(R u1 Z414 1),(R (R Z5008 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z6030 u70 70) u74 74),Z1306,Z1306⟩,⟨Z2356,(R (R Z7096 u74 74) u94 94),Z2356,Z2356⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z743 79),Z5103,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1503,(R Z6210 u82 82),Z1503,Z1503⟩,⟨(R Z2478 u40 40),(R Z7637 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1631 u24 24),(R Z6686 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R (R (R Z2884 u24 24) u40 40) u52 52),Z3763⟩⟩,⟨⟨⟨Z160,(R (R (R Z4931 u12 12) u76 76) u84 84),Z160,Z160⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),(R Z5539 u120 120),(R (R (R Z1285 u73 73) u81 81) u121 121),(R (R (R Z1285 u73 73) u81 81) u121 121)⟩,⟨(R u106 (R u98 Z2179 98) 106),(R (R Z6833 u68 68) u94 94),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,Z3217⟩,⟨⟨(R (R Z484 u2 2) u42 42),(R (R (R Z5025 u12 12) u76 76) u102 102),(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z6078 u70 70),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u106 Z2375 106),(R (R Z7184 u82 82) u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z750 79),Z5110,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1510,(R Z6242 u83 83),Z1510,Z1510⟩,(R u49 Z2546 49),Z3618⟩,⟨⟨(R (R Z889 u2 2) u22 22),(R Z5234 u84 84),(R (R Z889 u2 2) u22 22),(R (R Z889 u2 2) u22 22)⟩,⟨Z1827,(R (R Z6730 u68 68) u70 70),Z1827,Z1827⟩,(R u49 Z2932 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4968 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1290,(R Z5785 u100 100),Z1290,Z1290⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6862 u68 68),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z660 79),(R Z5059 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1395,(R (R Z6106 u74 74) u83 83),Z1395,Z1395⟩,⟨(R u106 Z2387 106),(R Z7234 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3352⟩,⟨⟨(R u79 Z757 79),Z5115,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1519,(R Z6330 u108 108),Z1519,Z1519⟩,Z2767,Z3651⟩,⟨⟨Z978,(R Z5267 u84 84),Z978,Z978⟩,⟨(R Z2001 u40 40),(R (R Z6747 u68 68) u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u124 (R u106 Z3007 106) 124),Z3866⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4978 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R Z5978 u68 68),Z1296,Z1296⟩,⟨Z2319,(R (R Z7040 u74 74) u82 82),Z2319,Z2319⟩,(R u127 (R (R Z3263 u119 119) u123 123) 127)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z5072 u84 84),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6170 u82 82) u83 83),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7339 u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3412⟩,⟨⟨(R u79 Z786 79),(R Z5145 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6578 u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z2815 63),Z3739⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),Z5509,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R Z6760 u68 68) u82 82),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,(R u124 (R (R Z3120 u108 108) u123 123) 124),(R (R Z4910 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5533 u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6818 u68 68) u94 94),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3177⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5012 u12 12) u76 76) u100 100) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R (R Z6034 u70 70) u82 82),Z1307,Z1307⟩,⟨Z2362,(R Z7106 u74 74),Z2362,Z2362⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z744 79),Z5104,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1504,(R (R Z6214 u82 82) u108 108),Z1504,Z1504⟩,⟨(R Z2479 u40 40),(R (R Z7638 u94 94) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5218 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6714 u68 68) u70 70) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2885 u24 24) u40 40) u52 52),Z3817⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R (R (R Z4933 u12 12) u76 76) u84 84),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),Z5541,(R (R (R Z1286 u73 73) u81 81) u121 121),(R (R (R Z1286 u73 73) u81 81) u121 121)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z6838 u68 68) u94 94),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,Z3224⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z5046 u12 12) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R (R Z1389 u83 83) u123 123),(R (R Z6082 u70 70) u108 108),(R (R Z1389 u83 83) u123 123),(R (R Z1389 u83 83) u123 123)⟩,⟨(R u106 Z2380 106),(R (R Z7216 u82 82) u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3317⟩,⟨⟨(R u79 Z751 79),Z5111,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1512,(R Z6246 u83 83),Z1512,Z1512⟩,(R u49 Z2550 49),Z3619⟩,⟨⟨Z922,(R (R Z5259 u84 84) u102 102),Z922,Z922⟩,⟨Z1873,(R (R (R Z6731 u68 68) u74 74) u82 82),Z1873,Z1873⟩,(R (R Z2989 u42 42) u60 60),Z3831⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4969 u12 12) u76 76) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1293,(R (R Z5954 u68 68) u70 70),Z1293,Z1293⟩,⟨(R (R (R Z2240 u99 99) u108 108) u123 123),(R Z6872 u68 68),(R (R (R Z2240 u99 99) u108 108) u123 123),(R (R (R Z2240 u99 99) u108 108) u123 123)⟩,(R u127 Z3248 127)⟩,⟨⟨Z688,(R Z5061 u84 84),Z688,Z688⟩,⟨Z1396,(R (R Z6134 u74 74) u99 99),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7247 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3357⟩,⟨⟨(R u15 Z761 15),Z5127,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6346,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2778 u22 22),Z3686⟩,⟨⟨Z984,(R (R Z5281 u84 84) u102 102),Z984,Z984⟩,⟨(R (R Z2029 u99 99) u119 119),(R (R (R Z6753 u68 68) u82 82) u94 94),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,(R u124 (R u116 Z3108 116) 124),Z3868⟩⟩,⟨⟨⟨Z353,(R (R Z4980 u12 12) u76 76),Z353,Z353⟩,⟨Z1297,(R Z5982 u68 68),Z1297,Z1297⟩,⟨Z2338,(R (R Z7041 u74 74) u82 82),Z2338,Z2338⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5088,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1452,(R Z6182 u82 82),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7567 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3417⟩,⟨⟨(R u79 Z788 79),Z5147,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6654 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2880 u40 40) u52 52),Z3756⟩,⟨⟨(R (R Z1181 u83 83) u119 119),Z5510,(R (R Z1181 u83 83) u119 119),(R (R Z1181 u83 83) u119 119)⟩,⟨Z2083,(R (R Z6763 u68 68) u82 82),Z2083,Z2083⟩,(R u63 Z3127 63),(R (R (R Z4911 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z5534,Z1235,Z1235⟩,⟨(R u106 (R u98 Z2167 98) 106),(R (R Z6824 u68 68) u108 108),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,Z3195⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5015 u12 12) u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,(R Z6050 u70 70),Z1308,Z1308⟩,⟨Z2363,(R (R Z7127 u74 74) u94 94),Z2363,Z2363⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z745 79),(R Z5106 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1506,(R Z6218 u82 82),Z1506,Z1506⟩,(R Z2503 u108 108),Z3613⟩,⟨⟨(R (R Z885 u2 2) u22 22),(R Z5222 u84 84),(R (R Z885 u2 2) u22 22),(R (R Z885 u2 2) u22 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6718 u68 68) u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2920 49),Z3823⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4962 u12 12) u76 76),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),(R Z5660 u120 120),(R (R (R Z1287 u73 73) u81 81) u121 121),(R (R (R Z1287 u73 73) u81 81) u121 121)⟩,⟨Z2191,(R (R Z6855 u68 68) u99 99),Z2191,Z2191⟩,(R Z3226 u94 94)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5051 u12 12) u76 76) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1392 u83 83) u123 123),(R Z6098 u70 70),(R (R Z1392 u83 83) u123 123),(R (R Z1392 u83 83) u123 123)⟩,⟨(R u106 Z2381 106),(R Z7226 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3324⟩,⟨⟨(R u79 Z752 79),(R Z5112 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1513,(R (R Z6250 u83 83) u94 94),Z1513,Z1513⟩,(R u49 Z2706 49),Z3620⟩,⟨⟨Z972,(R Z5264 u84 84),Z972,Z972⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),(R (R (R Z6737 u68 68) u74 74) u94 94),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u117 117)⟩,(R Z2990 u42 42),Z3832⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),(R (R (R Z4970 u12 12) u76 76) u102 102),(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,⟨Z1294,(R (R Z5962 u68 68) u82 82),Z1294,Z1294⟩,⟨Z2247,(R Z6873 u68 68),Z2247,Z2247⟩,(R u127 Z3252 127)⟩,⟨⟨Z689,(R Z5062 u84 84),Z689,Z689⟩,⟨Z1399,(R Z6146 u74 74),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7332 u83 83) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3359⟩,⟨⟨(R u15 Z762 15),(R Z5135 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6430 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R (R (R Z2800 u102 102) u114 114) u117 117) u120 120),Z3697⟩,⟨⟨(R u86 Z1051 86),(R (R Z5307 u84 84) u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R (R Z6755 u68 68) u82 82) u99 99),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,(R u124 (R u116 Z3112 116) 124),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z5002 u12 12) u76 76) u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1298,(R Z6006 u68 68),Z1298,Z1298⟩,⟨Z2341,(R (R (R Z7042 u74 74) u82 82) u94 94),Z2341,Z2341⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5090,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1491,(R Z6186 u82 82),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7587 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨(R u79 Z793 79),(R Z5153 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1606,Z6670,Z1606,Z1606⟩,(R (R (R Z2882 u24 24) u40 40) u52 52),Z3761⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5521,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z6774 u68 68) u83 83) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3153 127),(R (R Z4915 u12 12) u76 76)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p8756 ok8756)
