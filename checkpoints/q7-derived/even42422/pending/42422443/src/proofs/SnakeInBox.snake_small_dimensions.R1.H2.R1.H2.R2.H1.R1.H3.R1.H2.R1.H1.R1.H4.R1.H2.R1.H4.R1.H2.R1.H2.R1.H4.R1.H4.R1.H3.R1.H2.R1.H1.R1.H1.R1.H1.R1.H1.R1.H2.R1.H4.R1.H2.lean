import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s22968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774698308261478416) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 1008908577555300404) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 127555966140476) (lf 114912858300615) (lf 114912858300615)) (lf 112434528969722038816768052)) (node (node (lf 110512261111941) (lf 95662612267032) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915460059277) (lf 76974940848136) (lf 103915460059277) (lf 103915460059277)) (lf 64327672045589) (lf 1126034063100707004)) (node (node (lf 10035389081661512728584) (lf 7600833263271384809500) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11511308763640348606488) (lf 7674755338759085572108) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 1585337444088905808) (lf 3260715)) (node (node (lf 10537361555) (lf 8043735271623384268840) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 8560172049193664806954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835899593) (lf 3178861))) (node (node (node (lf 1597587) (lf 927820693310636048) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 136347495530548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412361) (lf 134153572876356) (lf 53331750412361) (lf 53331750412361)) (lf 16712130743)) (node (node (lf 13624369291) (lf 100060658843672) (lf 13624369291) (lf 13624369291)) (node (lf 130853629116558) (lf 107761266884616) (lf 130853629116558) (lf 130853629116558)) (lf 9003002017000365523092) (lf 8658034801)) (node (node (lf 5570207763) (lf 1116978477548339228) (lf 5570207763) (lf 5570207763)) (node (lf 1126002723126591642) (lf 97866467393556) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892581) (lf 3277117)) (node (node (lf 51131384569877) (lf 7822239236948668891180) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595147973) (lf 114362363281476) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3416479))) (node (node (node (lf 1220741) (lf 837755296490422296) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 1117015860944044084) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858284177) (lf 8707854105766852788298) (lf 114912858284177) (lf 114912858284177)) (lf 140754200461544)) (node (node (lf 95118293082253) (lf 113254932774936) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661834773) (lf 9003074032256896827400) (lf 33538661834773) (lf 33538661834773)) (lf 12765696388745191374874) (lf 3326211)) (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916332482716) (lf 8560172037099036901396) (lf 103916332482716) (lf 103916332482716)) (lf 15906709733) (lf 3342663)) (node (node (lf 121506572181645) (lf 8265069181109560524844) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314800843) (lf 1704016) (lf 129207314800843) (lf 129207314800843)) (lf 7584211047) (lf 5100699683))) (node (node (node (lf 1122313) (lf 981877083783626776) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 954876376337989708) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 9003074085033454960744) (lf 133605361377491) (lf 133605361377491)) (lf 16846266557)) (node (node (lf 9731956871) (lf 136347495825432) (lf 9731956871) (lf 9731956871)) (node (lf 135252212498582) (lf 127552744914956) (lf 135252212498582) (lf 135252212498582)) (lf 51133398294557) (lf 3424537)) (node (node (lf 3691175955) (lf 1116985074618105896) (lf 3691175955) (lf 3691175955)) (node (lf 125908377215173) (lf 134151559610406) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3424599)) (node (node (lf 1319055) (lf 9150404811357684154414) (lf 1319055) (lf 1319055)) (node (lf 51132458688525) (lf 129757942218856) (lf 51132458688525) (lf 51132458688525)) (lf 7852679251) (lf 1116971880478343184)))) (node (node (node (node (lf 548869) (lf 837748699420852240) (lf 548869) (lf 548869)) (node (lf 319523) (lf 927851479636181044) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 7674755369545411149892) (lf 114912858267791) (lf 114912858267791)) (lf 136905641320661)) (node (node (lf 900812294115631236) (lf 1116988373152940056) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906218125) (lf 9002641686692668473352) (lf 15906218125) (lf 15906218125)) (lf 121510330785989) (lf 1007735)) (node (node (lf 114908697059465) (lf 783712100559470620) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232299) (lf 9002920912068589207564) (lf 67624059232299) (lf 67624059232299)) (lf 1585337444088807456) (lf 3457325)) (node (node (lf 12550627475) (lf 8043744278822639026216) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 114361155321906) (lf 1646665) (lf 1646665)) (lf 1117020816129425608) (lf 3375473))) (node (node (node (lf 1409359877) (lf 1116971880478769168) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 113257214492724) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434513) (lf 9003056050843736145988) (lf 62127843434513) (lf 62127843434513)) (lf 16577781943)) (node (node (lf 42332338626565) (lf 1116992771199516696) (lf 42332338626565) (lf 42332338626565)) (node (lf 92487031319405306755432466) (lf 9002893888271801679880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1540295949585793046) (lf 1056881)) (node (node (lf 10403094675) (lf 837755297698627612) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 114359142055956) (lf 4094124061) (lf 4094124061)) (lf 1925351) (lf 3473729)) (node (node (lf 85837127663781805736280084) (lf 7822257251347178405932) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912455598217) (lf 129755526299716) (lf 114912455598217) (lf 114912455598217)) (lf 16846250187) (lf 3539327))) (node (node (node (lf 4764803079) (lf 954848888546885656) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 7822347328837284118582) (lf 15637749897) (lf 15637749897)) (node (lf 114912791167120) (lf 120960238452816) (lf 114912791167120) (lf 114912791167120)) (lf 2056427)) (node (node (lf 774704907479523466) (lf 7516815384) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852236853) (lf 7453151215494289850380) (lf 7852236853) (lf 7852236853)) (lf 121510733439131) (lf 3178765)) (node (node (lf 117108525670547) (lf 774711499985092648) (lf 117108525670547) (lf 117108525670547)) (node (lf 581699) (lf 111060607123476) (lf 581699) (lf 581699)) (lf 16443613413) (lf 3391821)) (node (node (lf 8117288054694580748428) (lf 9150593961442522431532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173398212802) (lf 134154378182736) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040943823) (lf 116553870237748))) (node (node (node (lf 40133315338245) (lf 94561490010136) (lf 40133315338245) (lf 40133315338245)) (node (lf 1053944579064422538) (lf 981901273039798348) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 8043744303020015894674) (lf 17248985277)) (node (node (lf 13892706443) (lf 7379454319987958022172) (lf 13892706443) (lf 13892706443)) (node (lf 8120623157) (lf 7231970430594467725324) (lf 8120623157) (lf 8120623157)) (lf 53332555702301) (lf 3490077)) (node (node (lf 14429642887) (lf 9150404808059149271080) (lf 14429642887) (lf 14429642887)) (node (lf 8412670170696942895236) (lf 107763548586026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 3375457)) (node (node (lf 87971266216078) (lf 837769590141796404) (lf 87971266216078) (lf 87971266216078)) (node (lf 44535388872717) (lf 134152364916786) (lf 44535388872717) (lf 44535388872717)) (lf 16846332147) (lf 7822122127965194256400)))) (node (node (node (node (lf 1138821) (lf 981863889644191760) (lf 1138821) (lf 1138821)) (node (lf 15369347241) (lf 109958679560244) (lf 15369347241) (lf 15369347241)) (node (lf 936862535504150670) (lf 8707773037675025088580) (lf 936862535504150670) (lf 936862535504150670)) (lf 136905641205973)) (node (node (lf 5033517067) (lf 5100699672) (lf 5033517067) (lf 5033517067)) (node (lf 1360147563759878158) (lf 107761266884616) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 134704470319253) (lf 2105595)) (node (node (lf 114909770817673) (lf 900805692213329948) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916399648923) (lf 120955675049996) (lf 103916399648923) (lf 103916399648923)) (lf 140752589652128) (lf 3506479)) (node (node (lf 14698373275) (lf 7600842279266732589100) (lf 14698373275) (lf 14698373275)) (node (lf 57729796874311) (lf 114361826410556) (lf 57729796874311) (lf 57729796874311)) (lf 1117020815994978472) (lf 3539313))) (node (node (node (lf 4630683653) (lf 8265096187314162008080) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 116555749425204) (lf 127005338427527) (lf 127005338427527)) (node (lf 62128917192781) (lf 127556637229126) (lf 62128917192781) (lf 62128917192781)) (lf 8121131113)) (node (node (lf 42334217805837) (lf 1008908577555300376) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 114358336749576) (lf 133603213598867) (lf 133603213598867)) (lf 135254360342726) (lf 17249018081)) (node (node (lf 14161207443) (lf 837755300114546716) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 127553281785876) (lf 4094074909) (lf 4094074909)) (lf 1089999768121016514) (lf 3178821)) (node (node (lf 121506572230797) (lf 8265042159511796252716) (lf 121506572230797) (lf 121506572230797)) (node (lf 8560226109437932765320) (lf 1622086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613) (lf 13086851096))) (node (node (node (lf 11208302727) (lf 85769423388696) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 9150593966940080570422) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 120960372670546) (lf 1728595) (lf 1728595)) (lf 16846315707)) (node (node (lf 1140973579) (lf 113257214492696) (lf 1140973579) (lf 1140973579)) (node (lf 3691405351) (lf 93467883945996) (lf 3691405351) (lf 3691405351)) (lf 990912328639266970) (lf 3408145)) (node (node (lf 116558232961156) (lf 837761893560385576) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630403) (lf 115458653700116) (lf 1630403) (lf 1630403)) (lf 2007269) (lf 3490127)) (node (node (lf 8117414157133615890572) (lf 95662612316206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634058124478159274122) (lf 134154512400466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040714415) (lf 819734300642705424))) (node (node (node (lf 79791760605869319544422404) (lf 954857684640038936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 1117015860944044108) (lf 59926403964941) (lf 59926403964941)) (lf 1744981) (lf 16443613405)) (node (node (lf 7600842263877932630150) (lf 7895963154052764991516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120623129) (lf 8707709956493916209164) (lf 8120623129) (lf 8120623129)) (lf 14832853205) (lf 3522847)) (node (node (lf 1677893641) (lf 981877083783921704) (lf 1677893641) (lf 1677893641)) (node (lf 98531217785703672605851654) (lf 1392682) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642343) (lf 3490145)) (node (node (lf 270365) (lf 1008906378532012084) (lf 270365) (lf 270365)) (node (lf 59929625468997) (lf 8707746011679214305340) (lf 59929625468997) (lf 59929625468997)) (lf 16577880243) (lf 756683907336044560)))) (node (node (node (node (lf 1204359) (lf 7822257235954015617040) (lf 1204359) (lf 1204359)) (node (lf 15302197380) (lf 117653516156980) (lf 15302197380) (lf 15302197380)) (node (lf 1712209) (lf 115461874925636) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 13624254603) (lf 123151745187864) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 127552476479496) (lf 131403384971407) (lf 131403384971407)) (lf 134704470204565) (lf 2056431)) (node (node (lf 936836693155233932) (lf 963856087936040988) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 846779546229620890) (lf 8707854071681992327180) (lf 846779546229620890) (lf 846779546229620890)) (lf 942183) (lf 3178809)) (node (node (lf 33537051025421) (lf 927836086473228332) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120437257) (lf 129754989428796) (lf 44535120437257) (lf 44535120437257)) (lf 7315742763) (lf 3252619))) (node (node (node (lf 13221568645) (lf 774704900767711256) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 1008926169741606964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 115462277578826) (lf 53331750363153) (lf 53331750363153)) (lf 1153058410315284712)) (node (node (lf 95117487743115) (lf 954873077803057176) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053390676114) (lf 129751499767816) (lf 133053390676114) (lf 133053390676114)) (lf 1108003719927611542) (lf 3219847)) (node (node (lf 1220629) (lf 954848888547278876) (lf 1220629) (lf 1220629)) (node (lf 103916399599773) (lf 103364025614356) (lf 103916399599773) (lf 103916399599773)) (lf 7047258181) (lf 3342661)) (node (node (lf 103914654638221) (lf 963864884029259820) (lf 103914654638221) (lf 103914654638221)) (node (lf 50033081294923) (lf 120959835799626) (lf 50033081294923) (lf 50033081294923)) (lf 15906726061) (lf 107213658423336))) (node (node (node (lf 11208417415) (lf 819747494782369816) (lf 11208417415) (lf 11208417415)) (node (lf 129204361732267) (lf 954873077803089992) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092925651) (lf 127558113624156) (lf 133605092925651) (lf 133605092925651)) (lf 16846332141)) (node (node (lf 3154239499) (lf 1117009263874179096) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418983) (lf 111060070252556) (lf 135801968418983) (lf 135801968418983)) (lf 1810525) (lf 3522833)) (node (node (lf 1677910035) (lf 954855485616848936) (lf 1677910035) (lf 1677910035)) (node (lf 46734412161093) (lf 107763280150566) (lf 46734412161093) (lf 46734412161093)) (lf 6912794663) (lf 3375445)) (node (node (lf 188431) (lf 1008901980485484590) (lf 188431) (lf 188431)) (node (lf 51132458688581) (lf 1998964) (lf 51132458688581) (lf 51132458688581)) (lf 13577380161132323242064) (lf 927820693310210064))) (node (node (node (lf 110510650499207) (lf 95661001654296) (lf 110510650499207) (lf 110510650499207)) (node (lf 1351139265865949196) (lf 1117005965339525198) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 46734814781461) (lf 1153058959936815324)) (node (node (lf 44531361882121) (lf 774704901304713244) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120606745) (lf 8117450174931155845132) (lf 8120606745) (lf 8120606745)) (lf 15101304989) (lf 3309863)) (node (node (lf 3959660571) (lf 7822347321140702724136) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 134151828045866) (lf 118210990497927) (lf 118210990497927)) (lf 108807751456828358694338600) (lf 3178857)) (node (node (lf 6509830169) (lf 102259682132020) (lf 6509830169) (lf 6509830169)) (node (lf 100344827885064449117683724) (lf 114361826410556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138) (lf 7379472327789397770256))))) (node (node (node (node (node (lf 90117) (lf 9150359758868735950864) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 102262098051124) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967755) (lf 129754989428796) (lf 131405666967755) (lf 131405666967755)) (lf 13724904574675183108148)) (node (node (lf 110512261177481) (lf 954858784151683096) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 8117197971152999383048) (lf 130303739125901) (lf 130303739125901)) (lf 64327135043605) (lf 1153055660864929980)) (node (node (lf 10035389081661512712200) (lf 7822194192156302082076) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1531963) (lf 111060070252556) (lf 1531963) (lf 1531963)) (lf 1585320401323032608) (lf 3309867)) (node (node (lf 10537361547) (lf 8265096200508301541416) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 8707800044979138199594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899561) (lf 3244397))) (node (node (node (lf 873778601320824964) (lf 954842291477512208) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 954876376337989684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434569) (lf 8560280149878373056580) (lf 62127843434569) (lf 62127843434569)) (lf 16577880279)) (node (node (lf 13624500363) (lf 954863182198259736) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 8117450172732132589576) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1098999269653250196) (lf 8658034785)) (node (node (lf 5570256915) (lf 6863008536317934354460) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 103364025614356) (lf 1548349) (lf 1548349)) (lf 1925349) (lf 3350935)) (node (node (lf 51131384569869) (lf 9150404810258172526636) (lf 51131384569869) (lf 51131384569869)) (node (lf 110514274869385) (lf 1605700) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 3359103))) (node (node (node (lf 13221666949) (lf 900805692213133336) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 136347495825460) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573265) (lf 8707908148962381332554) (lf 123709085573265) (lf 123709085573265)) (lf 2056315)) (node (node (lf 95118293049477) (lf 116553870311448) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325524299827) (lf 81373255860236) (lf 64325524299827) (lf 64325524299827)) (lf 12765696388745191309338) (lf 3211529)) (node (node (lf 46732801187861) (lf 954848890426392604) (lf 46732801187861) (lf 46732801187861)) (node (lf 175930450870304) (lf 8707745989688981749780) (lf 175930450870304) (lf 175930450870304)) (lf 16443580645) (lf 3162443)) (node (node (lf 121508719730837) (lf 927836088755142700) (lf 121508719730837) (lf 121508719730837)) (node (lf 120410416439435) (lf 120960238452816) (lf 120410416439435) (lf 120410416439435)) (lf 7584211023) (lf 5100822580))) (node (node (node (lf 13745036271623) (lf 1008898681950502936) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944579064430763) (lf 1008919572671742028) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 133605092909203) (lf 16846135485)) (node (node (lf 11745239183) (lf 6420223628153316507676) (lf 11745239183) (lf 11745239183)) (node (lf 1107986125593821334) (lf 129751768203276) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 51133398229021) (lf 3375389)) (node (node (lf 12282159251) (lf 7379517376979811090472) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696404162) (lf 103365233573926) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040911047) (lf 3359067)) (node (node (lf 1269911) (lf 981880382318805038) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 134156257230956) (lf 59928551710733) (lf 59928551710733)) (lf 7852679219) (lf 6198808649475800924176)))) (node (node (node (node (lf 90119) (lf 79169937899536) (lf 90119) (lf 90119)) (node (lf 352291) (lf 954873077803057204) (lf 352291) (lf 352291)) (node (lf 131405666967695) (lf 111063828348996) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549)) (node (node (lf 2885787659) (lf 100059182432280) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 7231790284410349322248) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 134705007206611) (lf 1007727)) (node (node (lf 88520417976457) (lf 7600842270470639566876) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104750433446281242) (lf 114358605185036) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 141302345474257) (lf 3359023)) (node (node (lf 14698111123) (lf 8265123222106065813544) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453701) (lf 1458226) (lf 44535120453701) (lf 44535120453701)) (lf 1117020816129425576) (lf 3457393))) (node (node (node (lf 4630585349) (lf 7822347307946563190800) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 1117005965339246644) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750395977) (lf 9003074065242245660740) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871)) (node (node (lf 24740957921293) (lf 900822184887795736) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 108860778528776) (lf 102816619585683) (lf 102816619585683)) (lf 135804116164807) (lf 1056865)) (node (node (lf 12013707411) (lf 7600896313666168111132) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 115458653700116) (lf 33539064504349) (lf 33539064504349)) (lf 1990887) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 8264979109117012951084) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595131529) (lf 134153572876356) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155) (lf 107213658325016))) (node (node (node (lf 4765048839) (lf 963856087935844376) (lf 4765048839) (lf 4765048839)) (node (lf 127554691580040) (lf 8265096208204882935862) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329751184) (lf 127557308317776) (lf 123159329751184) (lf 123159329751184)) (lf 2056411)) (node (node (lf 774704907278172292) (lf 136347495530520) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7852171285) (lf 81373255860236) (lf 7852171285) (lf 7852171285)) (lf 138003542139083) (lf 3293453)) (node (node (lf 117108525670533) (lf 783718697629237288) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 8707773011286746021908) (lf 614467) (lf 614467)) (lf 15906676933) (lf 3359055)) (node (node (lf 8117414157133615939732) (lf 819750793317351470) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 981897982089117834) (lf 1720402) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040943791) (lf 136352529055796))) (node (node (node (lf 22541666230281) (lf 819749693805658136) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 1008922871206674508) (lf 1417261) (lf 1417261)) (lf 8929188018558074372242) (lf 17248919773)) (node (node (lf 11745222791) (lf 756690504405811228) (lf 11745222791) (lf 11745222791)) (node (lf 450601) (lf 7453331359479384997900) (lf 450601) (lf 450601)) (lf 51132995575837) (lf 3359007)) (node (node (lf 14429905047) (lf 837761894768394280) (lf 14429905047) (lf 14429905047)) (node (lf 1026937276495052932) (lf 108863060230186) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15503777959) (lf 3408225)) (node (node (lf 1318945) (lf 900819985864507444) (lf 1318945) (lf 1318945)) (node (lf 59929625501773) (lf 7453367414664683094076) (lf 59929625501773) (lf 59929625501773)) (lf 16443662547) (lf 9150287701274697891856)))) (node (node (node (node (lf 1204357) (lf 1008885487811067920) (lf 1204357) (lf 1204357)) (node (lf 11544100996) (lf 1117002666804314164) (lf 11544100996) (lf 11544100996)) (node (lf 1071971074416656526) (lf 9002920942854914785348) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443547861)) (node (node (lf 9597722763) (lf 113254932578328) (lf 9597722763) (lf 9597722763)) (node (lf 1360147563759845390) (lf 114358336749576) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 134705007206597) (lf 2105591)) (node (node (lf 720655664502898824) (lf 85767007666204) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399583387) (lf 127552744914956) (lf 103916399583387) (lf 103916399583387)) (lf 1153045214430625952) (lf 3522863)) (node (node (lf 8043618171440365453450) (lf 819749693805723692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535120453641) (lf 1540156) (lf 44535120453641) (lf 44535120453641)) (lf 1925227) (lf 3178869))) (node (node (node (lf 9463472261) (lf 1008885488885170192) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 1117009263874179124) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 53331750395921) (lf 134153707094086) (lf 53331750395921) (lf 53331750395921)) (lf 136905775554793)) (node (node (lf 81000834017446539126980612) (lf 102262098051096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102266796662930) (lf 115457848393736) (lf 102266796662930) (lf 102266796662930)) (lf 118211594469526) (lf 3162371)) (node (node (lf 12013756563) (lf 900805692481929244) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 129752305074196) (lf 4094009373) (lf 4094009373)) (lf 1876069) (lf 3195205)) (node (node (lf 121508719730843) (lf 900814490990870572) (lf 121508719730843) (lf 121508719730843)) (node (lf 1044945627757707400) (lf 127556637229126) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129722662989) (lf 136352529055768))) (node (node (node (lf 13355786375) (lf 1116978477548142616) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 1116992771199991862) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 127557442535506) (lf 50033618231379) (lf 50033618231379)) (lf 16846250203)) (node (node (lf 1140973575) (lf 1117005965339246616) (lf 1140973575) (lf 1140973575)) (node (lf 3691307031) (lf 7674611223571009454092) (lf 3691307031) (lf 3691307031)) (lf 1126020867820241050) (lf 3440913)) (node (node (lf 954848892909928580) (lf 900812289283096616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663171) (lf 127553281785876) (lf 1663171) (lf 1663171)) (lf 1876165) (lf 3539279)) (node (node (lf 270363) (lf 927837185984856110) (lf 270363) (lf 270363)) (node (lf 44535388921925) (lf 1802332) (lf 44535388921925) (lf 44535388921925)) (lf 1076488969238724782) (lf 837748699420622864))) (node (node (node (lf 79791760605869320014209030) (lf 1008900880973791256) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59927477723149) (lf 136347495825484) (lf 59927477723149) (lf 59927477723149)) (lf 51132995625029) (lf 16443613373)) (node (node (lf 1187857) (lf 8043537106642709839900) (lf 1187857) (lf 1187857)) (node (lf 434217) (lf 7453367388276404027404) (lf 434217) (lf 434217)) (lf 14832853149) (lf 3162407)) (node (node (lf 10330320810210796666888) (lf 1008898681950797864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 118211393167559) (lf 120957688315946) (lf 118211393167559) (lf 118211393167559)) (lf 66528037642341) (lf 3514795)) (node (node (lf 6509830173) (lf 100063074762804) (lf 6509830173) (lf 6509830173)) (node (lf 51132458639373) (lf 108864268189756) (lf 51132458639373) (lf 51132458639373)) (lf 16846315731) (lf 7822176171160722800656)))) (node (node (node (node (lf 1597575) (lf 900799095412162576) (lf 1597575) (lf 1597575)) (node (lf 15302230148) (lf 119852807847988) (lf 15302230148) (lf 15302230148)) (node (lf 53331750412365) (lf 120959433146436) (lf 53331750412365) (lf 53331750412365)) (lf 16712130803)) (node (node (lf 11476787339) (lf 7516618776) (lf 11476787339) (lf 11476787339)) (node (lf 96218677297294) (lf 129751499767816) (lf 96218677297294) (lf 96218677297294)) (lf 1098999269653364932) (lf 2023663)) (node (node (lf 936836693155233928) (lf 981870486713958428) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126003273486450858) (lf 8707908114877520871436) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 843811) (lf 3359035)) (node (node (lf 51131384569883) (lf 954857684640104492) (lf 51131384569883) (lf 51131384569883)) (node (lf 57729259970569) (lf 134153036005436) (lf 57729259970569) (lf 57729259970569)) (lf 7181262891) (lf 3449251))) (node (node (node (lf 10000375941) (lf 783712100156669976) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 119854284357684) (lf 1384489) (lf 1384489)) (node (lf 62127843385361) (lf 120959835799626) (lf 62127843385361) (lf 62127843385361)) (lf 140754200477940)) (node (node (lf 95118293049483) (lf 1008916274136809496) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074931) (lf 134149546344456) (lf 4094074931) (lf 4094074931)) (lf 1794139) (lf 3252619)) (node (node (lf 46731190509587) (lf 1008892084881031196) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685107373) (lf 7453367392674450538516) (lf 12685107373) (lf 12685107373)) (lf 7852630117) (lf 3162439)) (node (node (lf 121506840682637) (lf 1008900880974053420) (lf 121506840682637) (lf 121506840682637)) (node (lf 50032947060747) (lf 127556905664586) (lf 50032947060747) (lf 50032947060747)) (lf 15906676909) (lf 95661001654307))) (node (node (node (lf 13355901063) (lf 900812289282998296) (lf 13355901063) (lf 13355901063)) (node (lf 102815948431499) (lf 1008916274136842312) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211795902611) (lf 129757136912476) (lf 118211795902611) (lf 118211795902611)) (lf 16846332125)) (node (node (lf 3154239495) (lf 1117012562409111576) (lf 3154239495) (lf 3154239495)) (node (lf 100617260679318) (lf 114358605185036) (lf 100617260679318) (lf 100617260679318)) (lf 53332555817045) (lf 3277077)) (node (node (lf 1677910023) (lf 981877083783725096) (lf 1677910023) (lf 1677910023)) (node (lf 97926681079912863791333380) (lf 114360350015526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040927463) (lf 3391829)) (node (node (lf 1288047087359016974) (lf 95665028235310) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59928551710789) (lf 127558113624156) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132323209296) (lf 954842291477086224))) (node (node (node (lf 110512261111943) (lf 819750793317302296) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992683) (lf 1117015860944175200) (lf 12684992683) (lf 12684992683)) (lf 64327135158293) (lf 1153058959936815292)) (node (node (lf 82209907356971112272592904) (lf 6862963500321660567580) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 335897) (lf 8707745985290935238668) (lf 335897) (lf 335897)) (lf 14832803997) (lf 3162411)) (node (node (lf 6107144219) (lf 8043708250025619996712) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 7674692304856976687146) (lf 127008023109831) (lf 127008023109831)) (lf 136904835915977) (lf 3211625)) (node (node (lf 270353) (lf 954865381221548084) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 8707800054874742849596) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 774698305845559312))))) (node (node (node (node (node (lf 155653) (lf 783705503489703952) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 1116994970222805044) (lf 15100813457) (lf 15100813457)) (node (lf 114912858300559) (lf 134153036005436) (lf 114912858300559) (lf 114912858300559)) (lf 13724918087123332661300)) (node (node (lf 900799099506311300) (lf 1008901980485435416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992653) (lf 8559919828922833928200) (lf 12684992653) (lf 12684992653)) (lf 12544308438262509879316) (lf 1056891)) (node (node (lf 79724190736521) (lf 8264916049926136627228) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064487979) (lf 8117477196528920117260) (lf 33539064487979) (lf 33539064487979)) (lf 1585337444088905760) (lf 3375405)) (node (node (lf 12550643867) (lf 954855487496159272) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 103366038880306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108474212521) (lf 3342701))) (node (node (node (lf 1089541) (lf 1008885487811264528) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 981897974504865844) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 8707854102468317904964) (lf 62128917192783) (lf 62128917192783)) (lf 16577880247)) (node (node (lf 7453250302387237781643) (lf 1008906378532012056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 8560172030501967134728) (lf 32439284441139) (lf 32439284441139)) (lf 1540278906820018198) (lf 1056889)) (node (node (lf 5570453523) (lf 9150404801462079504412) (lf 5570453523) (lf 5570453523)) (node (lf 4094124085) (lf 107762072190996) (lf 4094124085) (lf 4094124085)) (lf 1990885) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 837764093791649836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107132035271) (lf 120959433146436) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819) (lf 3383707))) (node (node (node (lf 1613957) (lf 85767007469592) (lf 1613957) (lf 1613957)) (node (lf 11342766217) (lf 9150485880549023481910) (lf 11342766217) (lf 11342766217)) (node (lf 123709085524113) (lf 9003074068540780544074) (lf 123709085524113) (lf 123709085524113)) (lf 8255135803)) (node (node (lf 702640716170477700) (lf 119852807847960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 7231790286609372577804) (lf 64324987412501) (lf 64324987412501)) (lf 121510733439179) (lf 3260681)) (node (node (lf 83418980840614172431630340) (lf 9150539909450900865052) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 8707754996888236507156) (lf 1597507) (lf 1597507)) (lf 15638241477) (lf 3244363)) (node (node (lf 121508719730829) (lf 9150539918246993887276) (lf 121508719730829) (lf 121508719730829)) (node (lf 129206509461643) (lf 127557308317776) (lf 129206509461643) (lf 129206509461643)) (lf 7584210991) (lf 13086851124))) (node (node (node (lf 13745036271621) (lf 92366493253656) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053937981860438154) (lf 113257214492748) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 133605361344659) (lf 17248985325)) (node (node (lf 13892722831) (lf 756690502795198492) (lf 13892722831) (lf 13892722831)) (node (lf 450613) (lf 134149814779916) (lf 450613) (lf 450613)) (lf 53332555767885) (lf 3391773)) (node (node (lf 14429642899) (lf 819747496258879528) (lf 14429642899) (lf 14429642899)) (node (lf 954873085387358340) (lf 97867943788586) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040911015) (lf 3391835)) (node (node (lf 1269903) (lf 1008901980485681198) (lf 1269903) (lf 1269903)) (node (lf 51132727140421) (lf 7674692309255023198258) (lf 51132727140421) (lf 51132727140421)) (lf 7718199347) (lf 702640710196887568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927820693310439440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 981894675969933364) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 8117477227315245695044) (lf 131405532717255) (lf 131405532717255)) (lf 16712114405)) (node (node (lf 5033271307) (lf 102258474123288) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 81372987424776) (lf 1433647) (lf 1433647)) (lf 134704470319301) (lf 974959)) (node (node (lf 114908697043081) (lf 819740897712701468) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104750433446215706) (lf 8707800028486463782924) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 123709890896033) (lf 3408175)) (node (node (lf 12550627467) (lf 981877085260431400) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 107764756545596) (lf 57729259987013) (lf 57729259987013)) (lf 1049465172316979368) (lf 3482023))) (node (node (node (lf 1409392645) (lf 8265069165716397735952) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 981901273039798324) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843418185) (lf 114362497499206) (lf 62127843418185) (lf 62127843418185)) (lf 2039929)) (node (node (lf 42333143965709) (lf 102259682131992) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 111059801817096) (lf 133603213631667) (lf 133603213631667)) (lf 118211661586583) (lf 2105593)) (node (node (lf 14161191059) (lf 7822257242551085383708) (lf 14161191059) (lf 14161191059)) (node (lf 33539064438813) (lf 1212436) (lf 33539064438813) (lf 33539064438813)) (lf 1990891) (lf 3522881)) (node (node (lf 86322065875085) (lf 837764096207568940) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035209) (lf 114362497499206) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 13086654488))) (node (node (node (lf 9597689991) (lf 981870486713761816) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 954863184077553718) (lf 1400875) (lf 1400875)) (node (lf 1008921229322158224) (lf 129756331606096) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056379)) (node (node (lf 774704907479523460) (lf 954876376337989656) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 64325524299797) (lf 8117234002149041668108) (lf 64325524299797) (lf 64325524299797)) (lf 121510733373595) (lf 3326221)) (node (node (lf 85771907383428) (lf 783718699239850024) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 114359142055956) (lf 680003) (lf 680003)) (lf 1941733) (lf 3408207)) (node (node (lf 8117414157133615939724) (lf 837765192095268910) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053955576127045770) (lf 120960372670546) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040911055) (lf 702640708586242064))) (node (node (node (lf 40133852274697) (lf 900814488306286616) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538124898317) (lf 1117009263874179148) (lf 33538124898317) (lf 33538124898317)) (lf 8929206032956583854226) (lf 17248919741)) (node (node (lf 13892706439) (lf 7600815248872875294748) (lf 13892706439) (lf 13892706439)) (node (lf 450585) (lf 7674692288364302270476) (lf 450585) (lf 450585)) (lf 123709890978005) (lf 3473695)) (node (node (lf 963870385950048390) (lf 927833887450169384) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 111062083518506) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 3440993)) (node (node (lf 2214830105) (lf 100060658843700) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140365) (lf 107764756545596) (lf 51132727140365) (lf 51132727140365)) (lf 16443662515) (lf 6346436645261274316816)))) (node (node (node (node (lf 1597573) (lf 79172353818640) (lf 1597573) (lf 1597573)) (node (lf 15302230184) (lf 113254932774964) (lf 15302230184) (lf 15302230184)) (node (lf 1071971074416623758) (lf 114362363281476) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1117027414004498644)) (node (node (lf 10403029131) (lf 116553870114840) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 1114120) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 121510330671253) (lf 2105583)) (node (node (lf 7674566190327676371080) (lf 927827290380206108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393259) (lf 129751768203276) (lf 138001394393259) (lf 138001394393259)) (lf 140752589553824) (lf 3162419)) (node (node (lf 1286173) (lf 837764092583641132) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 120958896275516) (lf 57729259986953) (lf 57729259986953)) (lf 8255283307) (lf 3277173))) (node (node (node (lf 10000343173) (lf 1116971880479064080) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583082487942) (lf 1008923970718318644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62127843418129) (lf 114362765934666) (lf 62127843418129) (lf 62127843418129)) (lf 141303956283625)) (node (node (lf 81000834017453136196747268) (lf 109956263641112) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133053390700723) (lf 120955406614536) (lf 133053390700723) (lf 133053390700723)) (lf 135254360342678) (lf 3187075)) (node (node (lf 14161240211) (lf 7822320292945868685340) (lf 14161240211) (lf 14161240211)) (node (lf 33538661785629) (lf 134150351650836) (lf 33538661785629) (lf 33538661785629)) (lf 7315726437) (lf 3227973)) (node (node (lf 88521223348365) (lf 927836086473424940) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476249731208) (lf 114362765934666) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129722466349) (lf 85765396914204))) (node (node (node (lf 11208351879) (lf 774711497837576216) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 954865381221695546) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 129756465823826) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250171)) (node (node (lf 3154255887) (lf 1008922871206674456) (lf 3154255887) (lf 3154255887)) (node (lf 7986405415) (lf 103363488743436) (lf 7986405415) (lf 7986405415)) (lf 1126020867820175514) (lf 3457297)) (node (node (lf 116558702747780) (lf 92364077432872) (lf 116558702747780) (lf 116558702747780)) (node (lf 1728707) (lf 129752305074196) (lf 1728707) (lf 1728707)) (lf 7047274567) (lf 3162451)) (node (node (lf 270351) (lf 954858784151732270) (lf 270351) (lf 270351)) (node (lf 59928820162635) (lf 1900648) (lf 59928820162635) (lf 59928820162635)) (lf 62129722695761) (lf 900799095143333904))) (node (node (node (lf 79791760605869320014209028) (lf 94565516541976) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1351139264859291660) (lf 1008919573745631310) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 64327672045651) (lf 16443482301)) (node (node (lf 9346855575561) (lf 8264898035527627112476) (lf 9346855575561) (lf 9346855575561)) (node (lf 434201) (lf 7674728317161321299980) (lf 434201) (lf 434201)) (lf 15101305045) (lf 3211559)) (node (node (lf 1269787) (lf 92366493548584) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 127554758180906) (lf 127007486189767) (lf 127007486189767)) (lf 66528037642313) (lf 3539297)) (node (node (lf 2214797329) (lf 1116992771199516724) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 111063291478076) (lf 59928551661581) (lf 59928551661581)) (lf 16846315699) (lf 8043537100045640073232)))) (node (node (node (node (lf 1204363) (lf 8265042144118633463824) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 123151745384500) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 127556503011396) (lf 62127843434573) (lf 62127843434573)) (lf 16712130791)) (node (node (lf 13624270987) (lf 136347495333912) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 103363220307976) (lf 130853629149350) (lf 130853629149350)) (lf 990909030104334484) (lf 140754267586798)) (node (node (lf 936836693155217544) (lf 1008892084880834588) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126003273486450842) (lf 9003074034455920082956) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 876611) (lf 3391803)) (node (node (lf 33537050976269) (lf 1008900880973856812) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874249) (lf 108864805060676) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 3187075))) (node (node (node (lf 1155205) (lf 85765396856856) (lf 1155205) (lf 1155205)) (node (lf 2751782921) (lf 1117012562409111604) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 127556905664586) (lf 62128917192721) (lf 62128917192721)) (lf 136905708437736)) (node (node (lf 86321394720901) (lf 109958679560216) (lf 86321394720901) (lf 86321394720901)) (node (lf 3557187605) (lf 8707854069482969071624) (lf 3557187605) (lf 3557187605)) (lf 51133398278219) (lf 3293443)) (node (node (lf 29139004497941) (lf 7822347314543632957468) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 7674728321559367811092) (lf 12685107357) (lf 12685107357)) (lf 7315693637) (lf 3211591)) (node (node (lf 121508719763613) (lf 94565516804140) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233317385855918146) (lf 129755928952906) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 130307833233580) (lf 95662008336430))) (node (node (node (lf 13356032135) (lf 92364077334552) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 109958679593032) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361361107) (lf 134155183489116) (lf 133605361361107) (lf 133605361361107)) (lf 16846332093)) (node (node (lf 5301985295) (lf 123152819290136) (lf 5301985295) (lf 5301985295)) (node (lf 135252212596902) (lf 1146892) (lf 135252212596902) (lf 135252212596902)) (lf 53332555817037) (lf 3293461)) (node (node (lf 3691192343) (lf 1008898681950601256) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115941660810297348) (lf 1359910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 3424597)) (node (node (lf 1319067) (lf 1116988373152989230) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 129757136912476) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161132188991568) (lf 1008885487810838544))) (node (node (node (lf 92918464454789) (lf 837765192095219736) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234445) (lf 5460866824533992112136) (lf 11611234445) (lf 11611234445)) (lf 64327672045637) (lf 1153058959936684220)) (node (node (lf 10035389073414974177288) (lf 7379472334386467536924) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 991273) (lf 9002893890470824935436) (lf 991273) (lf 991273)) (lf 1008927827197329564) (lf 3195179)) (node (node (lf 3959644179) (lf 8265069178910537269288) (lf 3959644179) (lf 3959644179)) (node (lf 118211393151111) (lf 103365502009386) (lf 118211393151111) (lf 118211393151111)) (lf 136904835915945) (lf 3260777)) (node (node (lf 6509830161) (lf 963872580610506804) (lf 6509830161) (lf 6509830161)) (node (lf 12322920481182758551566) (lf 9002947960054632546364) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13724918087124272316500) (lf 7822194185559232315408))))) (node (node (node (node (node (lf 286725) (lf 819734300642934800) (lf 286725) (lf 286725)) (node (lf 123156108116112) (lf 109956263641140) (lf 123156108116112) (lf 123156108116112)) (node (lf 131405666967751) (lf 108864805060676) (lf 131405666967751) (lf 131405666967751)) (lf 16712114419)) (node (node (lf 900812294115631238) (lf 95665028186136) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906349229) (lf 8707493781512778776584) (lf 15906349229) (lf 15906349229)) (lf 12544308438262509764628) (lf 1056879)) (node (node (lf 114908697059469) (lf 774704905331245084) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064422427) (lf 8707773006888699510796) (lf 33539064422427) (lf 33539064422427)) (lf 12987084341976316379168) (lf 3391789)) (node (node (lf 14698127515) (lf 9150539916047970631720) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 107764085456946) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136904835670185) (lf 3285391))) (node (node (node (lf 872488965) (lf 79172354015248) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 1008919572671742004) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412305) (lf 8707908145663846449220) (lf 53331750412305) (lf 53331750412305)) (lf 16577781975)) (node (node (lf 1155085) (lf 100063074762776) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 8707745983091911983112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1540295949585891350) (lf 8657969249)) (node (node (lf 10134659219) (lf 7379535384781250838556) (lf 10134659219) (lf 10134659219)) (node (lf 4094124077) (lf 111060607123476) (lf 4094124077) (lf 4094124077)) (lf 1876163) (lf 3408193)) (node (node (lf 85837127537679366701088780) (lf 7600896322462261133356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 128107132035269) (lf 127556503011396) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 3506559))) (node (node (node (lf 2617319431) (lf 927827290380009496) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 1116992771199696950) (lf 15637749927) (lf 15637749927)) (node (lf 123159329751240) (lf 115462680232016) (lf 123159329751240) (lf 123159329751240)) (lf 2056435)) (node (node (lf 774698310208405636) (lf 123151745384472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094074901) (lf 7305577262904345001996) (lf 4094074901) (lf 4094074901)) (lf 138003542139091) (lf 3293449)) (node (node (lf 83418980840616371454885892) (lf 774711498374479912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 565315) (lf 7674755343157132083220) (lf 565315) (lf 565315)) (lf 1908965) (lf 3293515)) (node (node (lf 6936696433977169445004) (lf 1008900882047959084) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314768011) (lf 129756331606096) (lf 129207314768011) (lf 129207314768011)) (lf 7449731119) (lf 116553870114851))) (node (node (node (lf 22541129293829) (lf 1116985074618007576) (lf 22541129293829) (lf 22541129293829)) (node (lf 1053944578930204810) (lf 1117005965339246668) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 8929206034056162730178) (lf 17248985309)) (node (node (lf 11745222795) (lf 6862945485923151052828) (lf 11745222795) (lf 11745222795)) (node (lf 3691421721) (lf 97865930522636) (lf 3691421721) (lf 3691421721)) (lf 53332555767837) (lf 3473693)) (node (node (lf 12282159239) (lf 8043600163634562908200) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 103365502009386) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781959) (lf 3318163)) (node (node (lf 1237135) (lf 8265069182209072152622) (lf 1237135) (lf 1237135)) (node (lf 59928820162629) (lf 9002947954557074407474) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691) (lf 7379400270195359711248)))) (node (node (node (node (lf 1106053) (lf 954842291477315600) (lf 1106053) (lf 1106053)) (node (lf 11611218053) (lf 1008916274136809524) (lf 11611218053) (lf 11611218053)) (node (lf 1071971074416656582) (lf 8560199085085080240196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16712114389)) (node (node (lf 2885902347) (lf 109955995041816) (lf 2885902347) (lf 2885902347)) (node (lf 1360147563759878182) (lf 8707529810309797806088) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 117112149942421) (lf 1720445434587955310)) (node (node (lf 114909770817677) (lf 837755296490618908) (lf 114909770817677) (lf 114909770817677)) (node (lf 103916399648939) (lf 115458116829196) (lf 103916399648939) (lf 103916399648939)) (lf 140752589652176) (lf 3457327)) (node (node (lf 14698111115) (lf 1008898683024703528) (lf 14698111115) (lf 14698111115)) (node (lf 40136939708425) (lf 111063291478076) (lf 40136939708425) (lf 40136939708425)) (lf 1117020816129196200) (lf 3506545))) (node (node (node (lf 4630618117) (lf 927820695592353808) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 1008922871206674484) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388905489) (lf 115462009143366) (lf 44535388905489) (lf 44535388905489)) (lf 8121147497)) (node (node (lf 42334217707533) (lf 954865381221548056) (lf 42334217707533) (lf 42334217707533)) (node (lf 133602945163411) (lf 8707773004689676255240) (lf 133602945163411) (lf 133602945163411)) (lf 135804116164759) (lf 2105569)) (node (node (lf 12013723795) (lf 8264979100320919928860) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 120956211920916) (lf 4094074925) (lf 4094074925)) (lf 1990851) (lf 3547567)) (node (node (lf 103914386186381) (lf 900814488574951468) (lf 103914386186381) (lf 103914386186381)) (node (lf 936859236700815496) (lf 115462009143366) (lf 936859236700815496) (lf 936859236700815496)) (lf 9224444023324234301610) (lf 109964249595928))) (node (node (node (lf 10134560903) (lf 1008892084880637976) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 9150539923744552026166) (lf 32438747504683) (lf 32438747504683)) (node (lf 123159329702032) (lf 134154378182736) (lf 123159329702032) (lf 123159329702032)) (lf 16846315739)) (node (node (lf 1171471) (lf 1008919572671741976) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 8707529812508821061644) (lf 1499191) (lf 1499191)) (lf 1126020867820241098) (lf 3375377)) (node (node (lf 116558702747794) (lf 819747494782468136) (lf 116558702747794) (lf 116558702747794)) (node (lf 1614019) (lf 8707800032884510294036) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3457359)) (node (node (lf 8117414155484147122316) (lf 900815587817979950) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053962173196812426) (lf 127557442535506) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16040911023) (lf 79168327057424))) (node (node (node (lf 79791760605864921497911300) (lf 94563100622872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723179) (lf 123152819290188) (lf 59927477723179) (lf 59927477723179)) (lf 8929206034056095482002) (lf 17248788669)) (node (node (lf 13892968591) (lf 7822176177757792567324) (lf 13892968591) (lf 13892968591)) (node (lf 991287) (lf 103363488743436) (lf 991287) (lf 991287)) (lf 15101305051) (lf 3490079)) (node (node (lf 1677910025) (lf 954855485617045544) (lf 1677910025) (lf 1677910025)) (node (lf 47834058006599) (lf 114360618450986) (lf 47834058006599) (lf 47834058006599)) (lf 1908841) (lf 3473761)) (node (node (lf 2214830097) (lf 954863182198259764) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162573) (lf 8560172059089269456956) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275) (lf 756683905725431824)))) (node (node (node (node (lf 1138823) (lf 1116971880478572560) (lf 1138823) (lf 1138823)) (node (lf 125355869667460) (lf 116553870311476) (lf 125355869667460) (lf 125355869667460)) (node (lf 1071970524325265550) (lf 8707800059272789360708) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7986896951)) (node (node (lf 11476770955) (lf 119852807651352) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 120955406614536) (lf 131403384971431) (lf 131403384971431)) (lf 134705007206549) (lf 2056439)) (node (node (lf 936828446616682632) (lf 954848888547082268) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001260109979) (lf 134149814779916) (lf 138001260109979) (lf 138001260109979)) (lf 876647) (lf 3227955)) (node (node (lf 33537051025429) (lf 94563100688428) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729796874309) (lf 127555966140476) (lf 57729796874309) (lf 57729796874309)) (lf 7315742795) (lf 3309941))) (node (node (node (lf 1122437) (lf 756690501989793816) (lf 1122437) (lf 1122437)) (node (lf 1035927981128999046) (lf 1117010363385823284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192777) (lf 8707800062571324244042) (lf 62128917192777) (lf 62128917192777)) (lf 1153058410315284712)) (node (node (lf 86321394720907) (lf 927851479636181016) (lf 86321394720907) (lf 86321394720907)) (node (lf 133053122240658) (lf 127552476479496) (lf 133053122240658) (lf 133053122240658)) (lf 135254360244374) (lf 3195139)) (node (node (lf 14161436819) (lf 8265042150715703230492) (lf 14161436819) (lf 14161436819)) (node (lf 11658617006051033448476) (lf 97866467393556) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 7852597349) (lf 3293509)) (node (node (lf 103914654638229) (lf 954857684640301100) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 1654858) (lf 1663051) (lf 1663051)) (lf 13429720636300764741676) (lf 85766403686428))) (node (node (node (lf 13355835527) (lf 92362466721816) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 1008908577555447866) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 134154512400466) (lf 120410953392339) (lf 120410953392339)) (lf 16846119099)) (node (node (lf 5301739535) (lf 116555749425176) (lf 5301739535) (lf 5301739535)) (node (lf 7986405399) (lf 107761535320076) (lf 7986405399) (lf 7986405399)) (lf 1126020317460381850) (lf 3490065)) (node (node (lf 1237015) (lf 927833887449972776) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 134150351650836) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3227987)) (node (node (lf 221199) (lf 981880382318608430) (lf 221199) (lf 221199)) (node (lf 44535388921869) (lf 1933420) (lf 44535388921869) (lf 44535388921869)) (lf 13577312605488510992464) (lf 79169937670160))) (node (node (node (lf 92918464454791) (lf 1116987273641295896) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532865973856059404) (lf 9150593980134220103758) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 64327135158341) (lf 15906611389)) (node (node (lf 44531361898505) (lf 756690506821730332) (lf 44531361898505) (lf 44531361898505)) (node (lf 991285) (lf 107761535320076) (lf 991285) (lf 991285)) (lf 123709890928797) (lf 3227943)) (node (node (lf 1946378259) (lf 1116985074618302504) (lf 1946378259) (lf 1946378259)) (node (lf 127008023060679) (lf 129753781469226) (lf 127008023060679) (lf 127008023060679)) (lf 62129453998121) (lf 3228003)) (node (node (lf 270361) (lf 900822184887795764) (lf 270361) (lf 270361)) (node (lf 59929625468941) (lf 8707773033276978577468) (lf 59929625468941) (lf 59929625468941)) (lf 16309182643) (lf 774698304234946576)))) (node (node (node (node (lf 1597579) (lf 900799097828081680) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 7516815412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523155985) (lf 129755526299716) (lf 44535523155985) (lf 44535523155985)) (lf 16712130775)) (node (node (lf 11476885643) (lf 900819985864507416) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149326) (lf 7453367386077380771848) (lf 130853629149326) (lf 130853629149326)) (lf 1098995421161226388) (lf 2105473)) (node (node (lf 3422724115) (lf 85769423585308) (lf 3422724115) (lf 3422724115)) (node (lf 1126003273486385306) (lf 93468420816916) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 106994141370981130044981282) (lf 3506491)) (node (node (lf 51129237020685) (lf 1116987273641361452) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912455614661) (lf 111063828348996) (lf 114912455614661) (lf 114912455614661)) (lf 16846266603) (lf 3219847))) (node (node (node (lf 13221601413) (lf 819740897712504856) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 123152819290164) (lf 7046766631) (lf 7046766631)) (node (lf 123709085573321) (lf 129755928952906) (lf 123709085573321) (lf 123709085573321)) (lf 140754200477928)) (node (node (lf 95117487743109) (lf 1117002666804314136) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171315) (lf 8707908112678497615880) (lf 7852171315) (lf 7852171315)) (lf 12765561280206010400794) (lf 3318163)) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992669) (lf 107762072190996) (lf 12684992669) (lf 12684992669)) (lf 7852564549) (lf 3293511)) (node (node (lf 103914386137229) (lf 1116987273641558060) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291179273090748661770) (lf 134153975529546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999) (lf 109964249595956))) (node (node (node (lf 7305658333200028598407) (lf 954855485616750616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 1008916275210747976) (lf 129204227498123) (lf 129204227498123)) (node (lf 120410819158163) (lf 134155988795496) (lf 120410819158163) (lf 120410819158163)) (lf 16846266589)) (node (node (lf 9731956875) (lf 1117015860944044056) (lf 9731956875) (lf 9731956875)) (node (lf 135252212596886) (lf 120955675049996) (lf 135252212596886) (lf 135252212596886)) (lf 53332555816989) (lf 3326229)) (node (node (lf 5838675991) (lf 92366493351976) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115943859833552900) (lf 127554489745446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257863) (lf 3359063)) (node (node (lf 1319063) (lf 819750794793762862) (lf 1319063) (lf 1319063)) (node (lf 59929625469003) (lf 134155183489116) (lf 59929625469003) (lf 59929625469003)) (lf 1990771) (lf 79172353589264))) (node (node (node (lf 110510650499205) (lf 900815587817930776) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218155) (lf 7231754255613330292744) (lf 15906218155) (lf 15906218155)) (lf 51132995510293) (lf 1153058959399813308)) (node (node (lf 10035389081661512728588) (lf 774704902915325980) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 991257) (lf 108861046964236) (lf 991257) (lf 991257)) (lf 1843297) (lf 3244331)) (node (node (lf 6107389979) (lf 927833889731887144) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 7453367404769078444074) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 128108608430249) (lf 3309929)) (node (node (lf 794657) (lf 981886979388424244) (lf 794657) (lf 794657)) (node (lf 12322920481182758518798) (lf 115461338054716) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13724918087124272316468) (lf 8264916043329066860560))))))
set_option maxRecDepth 524288 in
private def p22968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc3d2878d0dd61c2c3d186d50f1632ac14980ff020217642ed824d0aae011c04580270b3214d412987030dfe1d9c3cc86bd0eee1bdc006851f0446058430b81db0d1e05d4321831e9957171406a829099471a9c21e85069943030405d800500aa008a64fcbbf0d5a1a7208ec25704b20f3a08bc11d03c2045a64ec041043132663038530992f04dc2374c958d861cca10bc547042d324e015835a991f0d4402b80ef070d31d61f88c48855f008c64082af05bd31a601e8216986f02641e54c239906008c0c081e8904310f42128820981f1c94604c7a50e152fbe28381a717b71dac372c7a10dc92efe32486470a6103362d285d28193032400880cc972f02641e64b01978e0f6c5da4af59602305c57a8c0896032c041ee83db16192c0661b83f516012e1e2d483c90c9e14c25c0c1d701fd2dfe32584f30cfd2dce0bd84c295eb0f8c1ed8af496d717142ed421f81de087a5b4c099079d1176327845d09a52d86279833f000d2d7e2a08b598b4216f2598c50713c71cac3b8c7730ee1273e322817f06151e7e27b85108f07010c1b347478c1e19f23a1c5f7026e0ada0e8c5e70a62187430a41cf839e07740e84147858a120c08f81468d871e7c3614641888a145231ec6410d2618f239fc35b0e7b16dc39dc7350e2b1e643c146fb8e2a1bea38bc62b02d60b7a38ac79d0e611bd600b801101091bce29f803109060d7a36dc5f50cae0ae235cc62b02d612d235ac1f303b6141437587a50ed11a0e3c386da8d031d0c3ce86c88c0b18cc31a869c8a3300fc1b344d183c2077c150869b05c1055632584d2829f151c10a408982aa004c0a740878112003c043425186a6094202cc059046d0aa6012814c84a316b405183cc80cf195418d40258252049c0f440038006327c0128bdb05122f5a012c02b004a019c5d482218a9a086a07bc7150f3a1e4a034c5790e8e1bca033c2891751000e06a80f700d2019c03280d701e6033c0018c9e843f174420941ad838206fc00340098ba2105a002c1ad036a02ec0f481270009001e34086910d0500160628023035a06d46344003805200140038b2d17b6154c135827d069e16c401286bf06ce0dac2388009000606b40da80bb0292008c10f86b5044231a45b042218a6a146210fc6fb0e76094463a8b6f073e2daa004c2a90dea1ae437e825116e1001e0158029164a00ac012800704d609f45b482510dfa1ae437a873d055231d45ac8605173a06b40da80bb06a201740f481270045001e29a802b004a033406381c1037e025c04c8ba5171a2dfc5b48b73173d00160148025000a001c2a98221000a0024003c02b004a087c13e8ba71742328c10e800705362e741d2887e843f086c2a38551185100160148025000a154c10f822196623264594421f800a00262a9834f0b6200ac01480250eae0d9c1b58285043e001c4f1834f193213445af81ad036a02ec0a481e900b2008a003c009000e00042ac822106e21aee37c87670e7d087e6498c9907422eb2002c02b005200145c08b24800b00ac0148025000e0004135828504fa323c5d38b9716d2328c128821d0dfa1bfc35c86bb0dea1c5c110821f000a156416789ce970300ac01280cd018e07040df80970132086c5bf853b0a8e303c6118bef17022dce1ef8ca096db2e1c37d47798d6a1cea154c0070002155c1104005800e001416182a88e8f1e743bc46bf869e325a24cc79d0df5000e5eb85530a6a1afc1a78025018a0dac04c849509322f7c0018b79177e1ad42cc83df19391afe29a8553069e0094062836b013211c424a80030d6a146631885188007002400186fb0e8609445b68b730b2e0f7c1df4251800e000c2cc82508c0b00ac0148025000e000c5928c9504d60a2413e8ba916d2166412886fb0e061ad435f87930e8e18145d580c5004a0024001801d0132054c5cf8497077e32a61ef8ba48c0b0a245d48535050a2e34062801d02a611c431882c90c09329e14f8ca58d2a1a6433d4ca1800e000c13782510df61ad464e4b7f8b32165c5bf45198ef21e4c28c4c75801200042aa837097b7154c012821a8ef71ae43bd45198af214642fe4bcf8a8a32624f1cbc519422d6a268c34f193203141b58b3117c2025404c8495091e12645dd8bdb179e13441ef84bd13c631d43414ca38056323c0128ba716b23286123821885530c142f182a8993f009c56e47578aa6086a3a2c7450f321d5a64ec7810b6d2e1e3ce8780939f2e1c5d08b9d164a0a6c1d289cf17fa0b245d54c93974e2ecc6498bc4972f2e345c88c99172d326e3cf86f499330d3c1d38366992f153c24c836a992b00940664c93869e0e7c1b34c918d7e1d1a647c5470aa62e9a646c79d0de51c66379879d0e31303e2a38553181d322e3cc86fe9913040c643c76f190b1e3436a4c8382ca05a40114c8182ce058c0114c7f8c9631f60c384d298f703540804c7980ba08da63bc07700fa008a63ac69504ae0a7a639c2f705ca0bd44544bfd825617b415b4beb83be078c0e64be787ea2faa5f2cbe505920aec5f34be597ca0afc5fe4c7183c207940e64c6f871a0e6c55542ad8a560ab411c4c6d8d22096c18f4a5f8256008c29782b894b7296c21e881a903f297c219881e8f670bd417b87b298d70154634c05903d1319e01f836a98cb09cc1378ad098c7318c58a83f318b5318e1fa83f11621) (q (ReplayFast.packedGroup 6 0x1a7c52183231442354c52084310cde351c49081ff16620cf419f834309ba267c3948a3d0b6a1e1c0c385d909aa170c2e28d55998e28ac4ee80ef053d354e35785dc9aa307dc44e4d4f8ce6128a5edc1f317b534860c8865709a91e8634d84b68bbb0c8c51087a1142617744908d3d1a4229022eec9611486284c2bb8a21085a0c8c3548d4b0e4a1ca438d87870bae2dac2ed85b513ba1a2c2df85c3133e28ac19d80ef140a05e4186824d053d175e2ee86870bad35360f985069a9707c46a047a19442290c19187a114821a9c21881ff1a9334e439587710a11351e1918d4583e613a45984d4383f222723d0ca21148625843d08d2112411e861918d27102e07bc05684350f4232143948d418d520d0a3d0c7a1020534fe36b872a9a7b07fc35583430e561dc421585089a77038c14f4d2189f2348213cc34304f21c243944d398d560d0a69bc03704312f6e6518bdb03552cc63558b31068534d606b83fc9a670f9c56b4d318c961352697c72d0f2134b602586b30e6134ae10285109a5300dc6494d27888a349610285149a47346c2844d21840614425e8c41917a1347e20c8443148628ac2bb85c30bb534762838d1b8ee21e3a68cc74b0d9d345e2e8829e97a3343c0814b5196a22f4268ac2850f31339e2a283628dcf32143734cdf9946333e6438100994313642884c998082324e2a382189913061c51e4c7b8d821da263cc55f184b15042c54bef887a32246514b8783b61bba36cc0ff0bb21b643c84b7586e612da570c0af144122a65708be104e22dd23d4c0e705351e9e2198a208f4b04dc2fb82b88f4301ac44e403b807632823cec35319bd1cfe2a48c98868f0d1c39f479b872a333a3cac1f317dd1e361f18c248f17339c4544773868e31e23b3c34719251c2e018870a823b0d4c08e475186a62e1a0a3c031028d1d1e356874684a7082c129472f83f631ea111c20904450efe1a583be86b70d1c1ad435f868e0d7a1b8c34906e11bae39786ea8e5b1cbc39647138e5e1c4a36cc72f0db1076e3b981da8dd31dcc37447238ee61d4236bc7730dad0036391800c8d9b1c8c36646bd8ece1af2365c7670d951e1e3c6878a8e9f1e343a7470f8f1a1c3a384c78d0e111d763cd875c8ec31e6c3b047658f421d923adc7a10eb51d263d087488e3b1e8438e47078f421c1a360c7a50d811d8e3d287628ebf1e943af474b8f4a1d2a38dc7a50e351d563c387948e431e1c39046b38f3a1aca378c79d0ea91a3e3d4868e8ddf1e9c34741db8dde076a376c6ed03b51bae37881da8d831bac0ed400d8d82003235ec6bd00191ade35b800c8d671acc0064d13808612541b543bd86960ef222ac34d08a934161a78d0499f707fc67d4c67869e319a66dc34f19b533661aa8cd8994707f46514caf8b3632ba61bc353186d325e2fb8c9696d30d4c5b446f3868e1bca3cfc2030f3d2e5e1a98b968f070d3c3c14519869e146263fc4f318fd0da61a7836886cf0d3c1b34365869e0d921b5c34f06d50d8e1a7836287a30d4c1e843cb86a60f2a1e4c3530791119e1aa846688df0d54237446986aa11a21c2c35107090e1e1a8838687070d441c1437f86a20dfa1c0c35107010f361a983cc879f0d4c1e7446d86aa11b267fc35119fd34462a88c9c979f00fc5e746bf80861afa687c0ad144134363b686e18f361b82685c12d02a534261278a049a0f15a42b086389a0b152c1b54d03831e0552680c05100ba0eca67fc05d0ad60e1a67ec0eb01ce008a674cbdb19d10d761a3835c99f71aac2824cf989ea1442410c431104133de5978b95033a2b7a636c18d18d933461948cf096a32d4423d8477167d2d465a884831831258e668885b05da258a668c2fb19a133d632584f30cf911ae1aa846a99e70ccc678c4e713c533be0f8832902f206a24f1c1ff13c533b60bf86450983114c2604ceb8c9a0c6a674c1f309ce1412673c2fd05fe0bbc42c4ce58ac2162a584c3db07ea2c224b4c6930d2e19e2235c5f708d522a64b488a899c7060c05d81c699c3189c1bb84b697a32eac59a847917a111ae09b846a99bf0ecc1da8401070d278e355850513c60d0a66ec3530b5a14c24b4c2fb05da25a266dc04506d522a645482eb10cd3366096846c854f15a42b2869c841b08341534cd788f22a8266ac64d0639334e1aa846a99a30bac44f4ccf8aaa01242bc80710eff1dfc363c7670d8d08ce2b08232999b03541494ccb8c9a0c7a664c1850399331e2d680a304cd331627c844e9987080406081189983154410d4ad195a22b541378ae2997f14e42bc4cbd853a32ee2e785cb0a6132de105808b04a524ce1da83b3080e0e1a40dc81b126602ac4d74b19963230741ca8c068df709c437d4b1987360e3c6184b0582e22b2a57ccb05196e2be41ed8b18996f2c1465b83d915f532e616f8238996f0f7c582cb07160a0fc457949f598e632dc17682ff13e932de639889d05de222a65ac041029932ce34b86910c7d30961f083dd184932c62f485ed063532be105809104a532b6142877698f314f41af46fb87ea14f42cc83470416022c01782530df60d7a39bc7670e6d1e8e2a9804504311b763b386dc8f3300f41094777807a086a385c34707e6067c37981470dbf1ce439186de8dff0fc41f98a868dab15ac63c4617828606a228fc0e50825058621e81fd0d4e171406a83030ed2) (ReplayFast.packedGroup 6 0x6040c18022913b1a9c283876f0f0e1db43708005018208042ee87cb0b8a36ac06781d901ba044c51585db00c21104509857712c222740b98139038e338c0c08c76991317746444dab8b8a1a9c00285070ed21dbc6048787047f17642ed85b1047d363e35384e90a0e2cc43b4876f06520ccc6048787140a267c32686a7000a17743e58dab13ba363c6b882550b7e17642ed85b10ade19ec1458551017e36b410c4dab8d4e00142ee87cb0b8a17642ed85b10ade08fc06780dd14561104509857712c236b41458dab049a0444147821d049536b6086824b04fa332c0c48d7b045627d26d5c113051601f412d89f518ee32040c481e8847f15bc2ee82910526093410e823f05162584086824a9913136426e8c889b530bec44e4da7990a1bb26d2c7650e99368e0c28cca9b4332045fe4d9f8b8a03543b4876f181232143c38cab1b3e03fa6cdc6930d2e19fa6c1c5b70f0b1b343c24d0996d6328a607c5c7023a1e9c6844adf8d5e193433f4ad995be2b5c1ec8ad897a31d2c1fe4ae18d5e1442002cd9b000928de1ee8ba89467188c34e445f877209d62e383fc846317c434e411d8b8e0a42002ca41102e07ec5e885dd1486303c3538a37000a267c510844b0ba203bc14f82a1049a047426c84dd147a31fc0c3864b09aa331c44e831d0e861424112876f12c232140358102823b16d4651876b0e0e09d2002ca37102e07ec6078a4114862f442ee87cb1442112c22785d101de0a846c1829f140a095c08e8add01860a0c002800715c2139426e8a33147a184c3058c7f030e192c26a8cdd08be08c40114ae183f62fbc5978171113928de40b8a3715c2267a6cfc2710bb135be020821a946f029c40b81fb181e290c5208bd10bba2884225844f0ba203bc14f8d6f140a04740e78a3707e6139426e8a33147a31fc2478ba2946f28dc13f8bdc946f16c41fa80070d7e2e9208ec0ef0ba2136427d84f3194628cc51e811d0ed2105c3b18373146d360e0c28d829b3b00bc05a4d9b9aaa2f42607cbd113ba35546074d739ae60fcc1f08b9e9ae72e941ee8bb8981f290c2e2881701aa2f443e58a410d4e303c07f8d911ae61b3c64286d718121dbc3c78cab199a328c2ed826f043a15bc11f899f12c2366c107824b0176288422784dd09ca01ec51e8a330046117c63f4c0f8d4e17140538d9b133e303c2ec87890f2230243968cab04da34e2607c27304e234e46078caa9b371a9c2ee8d9b0a11322664481cc9b3717143b4876f18121e1c6558d998bb209342d8828a9b2f192c277867e9b2303542e286d897a336445108921102e2f445214cb184aa35bc0f28cca97a32f440568cb113ba17740f783330652267c5028255199607946b785bf0ba228ac06b87a71a3203fa658c5dd0d5207bc06a85c51ae6364c36c833306521b3c36b85b1133e2814604878f0c9a1abc6558ccd0bb619fc33d824d047e13d46588961042218526cacc850ede140a6c9c0d501fd36465108921148213a440b80ad03de290c2258ca30ede32146bc80ff06660ca406780d5133e28144ee85d11add363e12a86910d2a0c7c0f28d6e96d71dbc3c38c850ed2302406a85c516d6333412081009b0709546b78d818d320c7a6bfc54f06d135960ff86ab0a1132860fd80af1a7d17762ee8ca11aab080c6a3c6af09f21442691c06d0201328652185dd064629043538d81067a0cfc4cf81ff1a822cc439484d90f0e28842da84dd0bb228f42df85c30b8a192c0c38d5509a9305e69185d88f4f19346a345dd8bba360c5208a211aca290c650899f12421e9c6c18a41144202c43578d27142608142da8d7f0a2619dc27a8b0d14660d6460b8d8d807e0d926bfc7a71b0629045108ca1133e16d44908323088628ac6b6c5c31ad71aa46b54d6785360a842e582668f4f290c3d38817086a28823d3c7a71485351e1fe83b7077228f42778d668f4f1e9c52086af1942267c40b8323144216d46b686771afd1e9e40b87a71a8d362e27785109b1319141dc84c29a1f09642d74ca19486343c6c18a410d5e349c5098ca1085a2882650cd0f1b0629043578d27142608142ee8ca10a2613d45198a2106b235a41b28ba09ad301f405f81169943343c6c18a410d5e08146508d689b0f038c6c34d699b06290468784431456288449086af040a0cec502889d1ad214426c3c20f13ea089414d82a104ae1a6c6c2cc8105c135a60bc84f509de28cc51e813f077219146778d690985360e5218d471b0310c45104d479a8e24826bec0dd07fd343e5218921067628140bc81f10646205c6a5872b0dd235f43578d0f1afe10642874d7f92422f442874d0f89b2343c0d54bd19a961cac36b86a903e22f4451080ad1a7e035c515843f142601b444e4d7d9486248440b8a41087a351e6a38a2097b707cc21e80ab19462f6c3b781d7190a03fa6bdc0bf0172008a6bcc43d166135de11289f49a6b170c69a4d7581ae0ffc1ca85da9ae7035469fc3431a7e03fa6b8c0e31adf095414f4d6d944224844cf80b101922b8a6b5cd4b1a5e17626b4c7630dc5359e0c884d49acb290c20c8435083a10b440b8a2b1426020c10280e502351b9e37380fe9ac705fc2614ced80a208d251bcced146d2e065c081aa9ac3158411a4d5f8a960d8a6aec2030a29356e2a682149ab3061c26a4d578ad60e126a9c1e5022917762ee86950d22))) (q (ReplayFast.packedGroup 6 0x2fbe0fe8bee8e671ccc65f4e67804e1e6a732c01d02a5053600e814c9cc704ac0a64cdb8aa6336a682c26b1c6d1d9e1cd87668ea7168c13344bd8ea60ff2021c0431a09049625e81249cc317b472fc12b057139762a88e5a9c5317b47144e5b806e086a72cc04b0ab20dc272bc2851c910ef62cb83df097a0ef272aca1d1226137c50d4d138a96344a1afc3dd06bd394e1d480389ca30a1c10d4e4f8bda0ae2726c41b084a2322725c8c108622342724c5510eed391e1878340823b037408e4e4580823302721cd1b0a0d3906353843d1946346e68d85da9c7f04b42374e3d8a9a327271dc12b1969325e1aa8c969c730a1c71bc54d1add38d62d083c89ae7195c0c8831e95b335cc56c4d5780ba355a6a9c1dd1aa538ce2af8382899f192c26746dd897a29a2301c6dd0f2e180a718c5a30b7938be2d083cc9c5b16b41e74e2b811a0f8c0594e29861e0ae2713c6b9056d0efe0468597077d38962aa839500920dc265bc59904e232da711c557008d15e62aa83950af10efe1f183be9c430fd41ad4c418c56310270fc25b031a0c6244ec01d018d17960f8889c824b04942f284549c3b0f6c2cb85b69c370e942c44e19802600740624e178a82162270ac47b0bc2180a300c6310c01384e2f58cd2992b00ac1ae8c9500dd3846007821a9c1f16845cb4ddb898a119a4a7cddb129d383631880049c17003c00c81509c1301240b880709c0f025c1344e058b5a028c134459b8b360efa523c8cb05da291a701c329166138062b5805d047137fe2d08b689bfb005c06247cb8f9606a26fdc5451a2537e62628b689bef014c1c24df58a9e124c633403980720d9a4d1c2ed134537ce2f682b49be3153414487769bdf022c05a4ded803a05426f5c5eb1bd3150c30a4ddf8a96377a6f3c55f07093796096815093d727ac176888e9bc700e41d583669bc3153c6efc03906d537762f58cd89bb70bac17688569bb300dc6ebc551043137562e285d89ba71aa469fc1fb1a7d374623184b8846317d411841ab815a07bc0d54dcf8c16184c65d4dcd853e0a8412c82290a61372e2e2843b0bb5372628a81e1082509d606e8274967f0fd459f4dc788960ed26e2c1910cae134a6e1c6ad0c1e18ea6e0c6b10c7536fe06f80e1004536f619d8cca9b77320c25b4db9812e032a620c16b0971303657c878d181a0fd46204135826a04c40f44a37987e28dc58a4db78752205a6dac00f002e032a6d9c18503d136c60c2831e94f710c42128a6694e729cc53d4daf8ba203bc20a41b7836e00926d6c30d1b5a0d0a69cc24f064e19140bf8d39061a36b638e87268e13025c384477b8ef60d6a384c5a304c91c162e28327049e09dc382870918121ca414881d51a81368e19e8da29ac707fc69c4a798c8a358a539ca73083629e26d5c18519a936a62f686149a8705ec27086168b2319146a1458f8b1e14842c84b8183de1b5c3748b809a1307bc21e86a709ce3422643cc8701fd1e4635381fd0f21369e6d380fe9b43115c25a4c7b82be31ec2844047808e088a6aec5d11ab91b6e15c86db0bee134a6ccc0350109363e0b182da8e9f1d3c3b74d87854a273a6b8c16b096d357607782a09a87093c6558d430619354610f8cc71a2d351e00c814c8ea71bac3a9471f8dd21c7a6a1c71d0e19347e112829d05361a6c68f4d3d844a0a8468fc1e705c1345e0778d169993094c02386bd0e051dee2bc87338ef61cca607c061043a15bc1254a43839e31c40e68115006a01e46714a41807e3412510cc051672120c5f64a13840a1abc2894005800a290a40bc03906c9001640b8005144210c42168a411426190610286af0c81205e40b8005144210d45214b3183fe2cc25ddc12b02a12c065808ba0947b08143578514800b00145e04a2b8a4614b430a4a058aa208524eec213042a00442918264847f096c11f499f806e08823b6c7610ed925863248266924301ac080489d868606ac3e5c6e90e551e9e06b80fe8f23170c06b86d88bbb1abc6ae457783c21452117c22f047f0aac01140059aa2290c3548005113a110c51585c3144208142ee87cb047e27740718577133e16d42ec87910d5e1cb46a08333064e248450284f9030a332432681e9063a072c05b80bd1b4219f22bbc005113a08142bb8d47124115de11f89dd14861aa4002889d1442110c5158445142617743d389610aee347c3c8872d1a820ca45028d7104aa173c665858f0322063451e83cb07722eea3d3c23f13ba00143e58d86847f290c3548005113a110c51584451426177460787a7047e35544904c0f81ba290c35485c31442267c2da85d90f1e1e243918c09181d060e0c0818318ed1e9e06e85c30e561ca469e87230f0e04341ff85db072a2a5211fc005113a110c51580dd14861aa42e18a211a960ca450287a70ea61d2c3898789047d34f606e85c30e4a1ca460487871b320472644c0bd184522765208d43000a290c5208a211b1e248410086a70bba1f2c44e899f0b6a32242ec85d70b7e170c2e28a2b13ba0394220829f0542284c2bb8d3d12c20c9c1138a05030a193413081e9063a04bc0118c77017a044a644c005040217743e5878f0f221dc439685071a7213746448327147a02dc05e8107140a061c63f864b03d20c746408742913b00145218a411442363c49082010f960304644889d13ba361c6d4896099c7) (q (ReplayFast.packedGroup 6 0x2127bcc12d09353dde3d28e6109393dd657f8395162537f60078dfc9ee7386415c429581ba0a527b8c2ef107d22de7b888b711753dc621b8423119d3dbe0978ef89edb04246924f6b84b60292772c18d1dc93da610280e5088604627b3c24505c13bde7278f0695df2bbc5fa83dd17d92d0e1ee8b42968f03942084945968e251202fc0e100bd0ce671d83391cbd09a62d3826887270e4c77b8ab09ecb2ac460a839b18953d8e2a18f1e9ec3151478f4f5f840203040894f5d8ac60dfa766c1df1d993d6e070816700bd3d2e2908f4a9e07005c007822b1902017a5a3cf030286236259ecb47169e0f6c59e4f1b8d321a54305867a9b773a3415747b39e3636ea3d6c7b3000a0bfc3d64f5983ee07c40ff884e9eaf0bfc17b888e9e3317b478c4f558512045a499c9330ac60eca7a9c28b063a09a27a8cbe500093d3e2a08f1e9e9b1a6434a8ea11e3e3d2e29185d29e933d2448f832914053d26198832512613d1e2d283cc9e8b03942234f43812a024c0f4405780ae0e0a78ac0951e2925be274896e9e83027c0f44f3f854e08e279ec84f028622625cbc5a5172d3c6678c849e9e630e6c5404cf9840a33e276dc1df1e61272e07280831db50bc617889ca9e77169c1314d67802e03ac6b34f39827e256245bc425116d3cde2ad858c9e6b35cc27e49958a5614b42e948fb91f623e4194899491f70cc419288fa9e670b7c16e816704693cc60f381189e5f116425a4f2d83c60552795c4b1091a0eca794c1790656185a793c08916713c962d38e6a9e471e9435c4f218ab6162a78fc55b0b1139f62ce85bc9a1b173473e4bf789ce04fc2818bf19a1a05ca578cbf715e22fc25a0c57506b22d0278ec4b5096205a41c14f1b86aa0d4425849a385fe268a78cc3550bee14c23d0c1df0f41134611284d09e2f161c31f4f158362032a789c5eb09692cfe1c383b29207240c4348871028620e2565cb55167e2b2a788c00f04713c3e17a80048d8712dc36184b09b4b026c1324c2d989630541c68c2c9b1336246d2845e9e1b05044774f0b8c62312a784c2ff05ee21a2783c7a5093d36562798d5891fb02b447e40fb9b2a03ea419c8331acd3c167838f05123d3c1e09e813f14613c160a0894292073c1448188f89e0b04f409f899a9e0704f44a24f0183ba134a253c453094d3a1e1008e869dff13d425146c382ca11b235bc6c30d6d3bf6353850898df13bc26a4b19963231ba77dc4431a493be609981e8955f0bd41768992950f3be455783dd150d3be61ed8aac9def30b41c78c149deb06440c4846c9de705ac1704c438d321a5419e867e9637310c58d83dd184d0c4609983109dc3044c77081169de31d943934eef826a11b2776c0ad12913bae09b849c991f33fc647829a9dd30e0c075829a9dcb062463b4a5394a600144f982f11135294e52982f905d2229a529ca5305ce23824c7c2f512bd25fe4bf8ee5131d3b9e0c883209dcb106c4ba4ed180ba08d2419c0e71da120be41788330836209a637cab718de2a82188c31105713b8e100844702353b8610284469dbf1a5434d863e9dbb07e42844edb8882046a436c2f510d93b6638480889daf02540d780ca9dab0bbc43543138626099a769c1c301113b4604b829a9d9f071425147a9880609443d44ecd83ce044a765c5d108953b260e280c89d8f1a5434d86369d8b08941704ec385fe21ba481c14112053b0620182509d7f038c14d4ebd9d7a0bdc17a88e09d7b001475dc2ff11353ae614b85d295d7001417a887695d32bac1ed8ae89d6f080408d4af187ba2bc275ac097018d31160ee81e502252c766158c4507ba2c723d4c5d30f520f32759c12f056d3ac618f8db1031a032a757c201038d3ab62cb83469d570104109420d8402044a08fc11f041935d621d8d749b9b32ec6e64c7b83f231ea297c5a5079d0abe29782ae868f14f41a34ea38c463a8a300c5370c0117f629d85fc9cdf00c47374e15859a38523c8c4290f213a5e2ad8e96990f07f4643435f805e0d7a70ec53d1c39117e06e845e9b1305fc6c44d9383f6364a6bcc1fd1af13a360b38e8c9d530ccc6a54e238482388a6e8c6231ba11c263578cf8842f00dc10b428385061c226eec4911bb91d9e29c87669d4f154c6564ea5898a0f3a751c52f1906008c1bc84b699f700940a944db89b633ea521c201148535c63158d709d43156c2ae869c9bc715146f14e9f8a8a14623a7c54704950ffe283874f07fd3a7600e8013021e06ec06242178492085a555c05b07010e4e55583990726301a555caab07162a8274dc1e303be072274cc5a507a13a5e2ce85410a613a562b183829d271a6c0b484b71d23015c0f44e8f9d1e10e421b842b104d3a3e7478833085a2092747c43b085e29ba746c22b05c13a2e5e080f9952a03e456e4d29849234a2744c23105713a1e07281e89d0b0d442b58bbe9d0707c40fd81f70f992516429814112893a061928329123924661928329123139fe2d680a309e60f3a6bac5c301ae1cac39486d70e461e1c6ba81009cfb17242984c8781aa10f46438ca29cf7035c21485c307fd39e604b82669cef1a5434c86789ceb1ab431b4e7385de0bb446f420d8bc608324bec41d12f938260148e089ce30cf433e4e0d85963832737c47906bd39b61228dd89cd7025c13246dd88e60f6436e4e698a96146265fce191969) (ReplayFast.packedGroup 6 0x392a282c505090e1d6c3b54fb381ae3eca654c3db19513bbe7ec8eee9e83026c7a050178c4218fa80ac5c51a371a9c7e2843d1a35404e3538fc5087a367a3d8c7b1004540468088f0f1195404617b82ff1121403e2d083cea01b15f42c1853098c314f429c853f18c131361fa8c4ca017157c70b4fa7a0163e9c61a83e31615402e6268b1507ae30fa603c5290a46162a23dc47b180d3b0e76189bea01314a429185889df3058c77c90078c420b7a802cce3038d400e016819d01694006012803502a131565aa8c1f08f231527f2c1f703f61f72619cf850cf530be2cc85b6833f067c56181a115a927060228fe48c2310c44e0447b986611dc6174455824211ec2f084548c13184430485308b9f173c34e4ffb840203040e64fe78abe0dfa0c7c18f1ff500ce0198fe69fff150c2c44c7d827a28ba1e0c64f0a620f0426a45e98bd217ac63e41918322195c18e4ffd8a9e0d8a7f6c3530a923fb2340c6950d261a027fdc18b00450536008814c9c571abc7154ff98072045a329c64b09ad193e32786530a613fde07284149feb02841e74ff381ca330a732c0111cc93fc62ae86230a613fbe01e82189fdb16842984feb8a5216f2300c2cb0c013fa6357850e96eb1ac45ba4fe78132008a7f2c55306cd05f624c808f04a605f43594757808a1d5a3b6cefd0eda12a2283c6a70a0d33b669b852119d93f8e303860d1a193f86310869c9c5b028c716456b80ba15aa44ec01311393f7e635823895ff2bdc57f838d16253f767ee87f701621f927eec0ad015e23e247ec0af11f915ae2b583829fb7189c25b4961862a25827ecc5f30bde1a727ebc0e7053d3f560f681ef0fad3f4e2f485e70d393f4632683209f9f187430d85309f0b16e47c24fcd84fe347a715c4f50a1d2dd630f86368d030dcc5ba81e708290efe7158681077d3f262bd8fc88d87192c32386971cea183c30686c306ee2efa7e5c60f1ce93f163538fc49f9316045df4fc78d5a19e27e2c1fd087a142203ac2011d5e19dc0e44073895a016c1c2400180ea000403946038a7e051c2f186029f871ac421f850e9f832a545ea839b17453d761bf8f5d1f7f159c34e4fbd9d4216227ddcd57054217447ae4fb98d621442151ccc705453ede0fd83429f6b2e845e1847f16512f7e2af858893532f7c4cd832513512f7e197832713f52cae5958ba280af14ac02b448189022e945ef8483165d3ece2148dd2979b2e945e68f9b88f22cba791c5a9079136b6307871d89f6001a386cf230e2d0c3634886970c6d074e193824f0d5217140e9829103aa075c6d641d38e1a302438e8725061a074c6a04e43823a09d4391871083471a9c0f98e42833f067c0d18b229c2b14ec70a4d3983fe34e275cc5a71d713a4e3578e929e5f188c7974c6f8c9631ba6bec5c71af93bce3588d269b2b192c6ca4ed18c563bca6e8c56b1da136ae0b28dd0982f0cf46d549339f3624ca2eec033021a1772608cc171df92bee2038e948bbb17740654af58a6a02ca579caf515f60f9c1f783d515e525de4bb82fd1821144e102851297e307e45f84c1185f6232a583c4c9032526d64da89bb084a26f24d2c5a5079123fe4d288fe95f72bec1eb83e918212bee57d83d3160d3ec660a83f387e62c2a7d7cb0b186a0f7460a4fa98ab6174a5d5c5410b792cd62a5803892ff078c269497d92fe3ea4218897c8903120459a847d16491206240847f1755347607181128bb31a9c68e85d89f5b169c1454eb98aca3ae27d5c55b0a8e16327d4c973084a25b27d3c3ef07aa2c0a7d2c563080e174a2cdc59b1a813e8e45b88bc8b3734bc7ce40918122166a681cd031c5d3e862a58e7c92ef217417f89769f03159411a4b2b97b2120c59646dd964e2cbc59286dd16553dc65d88ba3071e2a5276aced517813d965d88a95072a2f525d3ca9517aa09045ae4a998ab60e762a0858c87333d941cc8397073a2a421ccca9907322e9a78ec6a71c852d1e2e48b69168d3a4e27a85129b070dfc74a8e731b0613247494ed5952a0e645d140cd881a03326c1ce951ce600642364c658bee3e02059c59904e2022c6c180b297672ec45d1838d17a92e7e1ea83e7173d0e466168391174e0e2c5d94b9996ce09c45cc4b7784da31945bb4c178d4e346a4d1c9a31daa21da22fc41d08bd249678e892497071a9c60b49ad961a2fec1368b82934b0ca419989a4926304d42344907935a241c19389309e3b0bfc7b84c17886216d460b4e738d36158c78e8f5c94a339cc52882ff11493e7e17782ff11413e7635485d8973b2f4c5d18bb70dba2f2a1c8c391072e2e726a4cbd50c622f6252bc6a7182d26ae0ff86ab1a9124164d5892f064e24124d6c333065226b24d5c333065226aa08ac1df03ce04524f2ca57049e27927cdc351069e0eca09bc137093d3e660c48f6f0641249649282ed10a534960868d249f2f04b42fc4a519ce6294253dca7b14e51c7e19589cf0e3e350a5bfc33f16fd3e5634a85150a2213bc606c5a508060f2257cc4f10cf11e3657c8c0d0f1a0fdc1f98c109f270cc459c4f918f4a3102025c04b04453e3e0ef85109f1b13d433e4f8b81ae03544f34a75883e29d27c4c4f50cfd3c2e7858c4e9f0f1a6434a8289050a19ea7c2c5bb0a613e0e7b780229f0304dc2364f7f89de19e27becf7d05ea0bdc3f04f7d800a0bfc3e74f7b8066)))) (q (q (ReplayFast.packedGroup 6 0x15ec2984d3f8d4e3532650c0ad17012f460558d3e84cb028c2d682648d0f035c0fd80af19420ee407f868717a21b3a6ffcdff079e16a433f500d8d5a040a802c5c30b6a166a801c0ed00453fde1998b309b6b36d40894ff18cea17ac77a8cd49e5b115c6d084f11e59337e21e81fd19bd188e2588d710c460ada5acc54b16b1171e325867a852b171c14a4b7783e62dda7f2c4ed0a22077c6d04fe3867e073a7ebc5610a8618d43028fd30b5614c27dfc5631f7d005600a904e9f9f005481f4f85802a3e1247ec01511f93f2600a900c8c1300543044033802a00ca619c01518650f0600a83c08c9f00543274faf802a3fc20c7c015031d3e0e00a9004991300546444ce3802a338a78cc0151f911b0e00a86c29e2f00547e74d85802a3612781c0151fc53b9600a8f82847f005411f4e97802a3b920c1c015030539be00a8f029a1b00546864a43802a290a728c0151d2d373e00a8dce9b7f00546df4dcd802a373265dc015197508be00a822e9af700546bd4cbd802a32f201dc0150075327e00a8c9e8e7f005439f4c23802a308a0e8c01503a12efe00a8bbe990300546404c83802a320a63bc01518ed008e00a80228a6300542984dbb84a240ac4d28fd69a5b149469647b183e61ec21a8c5c506a132c619d8cb095f3192c57c4b1d83122c726cbc1ff1fc933b61228cec9b23172481a4cfd802a33f26c1c5631b0534b62958f1897ef07b45fb4b47968e3fda647c6251b750abe31282ae8b23345c647417f82fe164236cc435015e16d436c47c58d4e1f1267bc6af1b2d32a626f8b30986b3f441a0435b83f60d6a616c6ab01ae34fa609c64b0cf92ffe2188d44977308143844b63827e05044894b1d85560c82584c5d11e8d29c65388a67084a29ca3fdc0150c1e1a5c7e48e74868f10f421887fa805700ac1a3419f833e33da57ec17115291f6621a841d0fb11f2e29f835c8f8b07f421e8d908f63139c79447af8c423d9a3d5c58704951ce634c867c8d9b1ac478b46b78c420b822edcbdd19522ee2293c6970cf911ee58e8b0918260f8c57e40718d6e01c223bc4fb09410f7610080c11a390e5e0fe9012871b07f4667435f81c640921adc5c31ca10d56223844f06a7039420b43518d52176a1a7c43520450d163e58fb6841302b464341038c4218ea010c6211b81007e05585e48037188416e4015803609ac29380150435006e1a78ba3186a040c1a987ab003e006c04683dd005e00842938015043634a41438b9304121ce41a8834484130f74017835f071a0d6a081c1030f5634a41a9801b011a0f74017802104121ce41a8c6cd016a065465a420987ba00bc1a7835106a9040e00f80150f5639b4694810306a6006c1ee802f069e0d44104834506ab2ecc1ad4345811a1ce4366900316590826046802f068a0d441aa8bff17e62ce45b18e6f0242082469643538f5614e4835824917a9007e3d5834f06a22f5c00f906b04922eca00fc59700360f7401783468037149c00a8219069e2e8c3d583970036020c3d7401b88ee0d4c5db8add05122f5c1ed80210036007c00a87b105ea1f1223bc01f002a031c56e43978f56092400d8015071202143d5834f06a22bfc0868c2d07160e5c618438d869e0d441aa847b071a314c23b8c5e986b0d4c5db40fb886607f407d43d7986a3ebc60583d715ed28de51b906d18160f8c57b506f89f6126a0b0c161087a2daa836c3db07ea2c0a3dfc49f0cea12723d5c7ab069e0d447b887af8f7e0bd43d7506b8a4e005410c47ab8a4e00543d5823b04311eb65d183db176d1eae1a8834f07661eac2c387ac8f731a5c348863a8f571eac17a87b8a0d302b456e404b8ab2012a833c63920cb1a5c33d46178b8a2e0a19ac3350c2d24860fa8920a0c7170c52b5061815a2fba62ecc51183611dc62e400981de002282fce4f0f4a04cc0aa505d9aba3a54150505b8cd6197c34e50599fb211b282bc2e120ab159c3158df69ed706347b55053982a313c2418b4ca0a31ac431f4fb1884228fa1f9c59d0b3e1a721f6c3f31f620fb457b504f997614c42d1829ea09b3c1442881431135412e332866b094541263108dc2a08f188482149e18b3a168c69d48a7914e0bb44f0504582ca2f8a821c6ad0c7d41062f5846ca06b03a481a503f8c0e1834298503d947e10cc40a49e185ca226a173c2e713c13b3e6ae825093e7395c76748a793e60bd4453503b8ace187c1c35039898a127a3a9c5a30ea523f629688fca06f00c41ad446381ca037c1e6437786a20ddc0b284b508c614c261ad03718690fce1f283f29cd709f4735503787a60f745854c35986a0fa458147538ea6098c04d82a0a06b0f1420950338d62187c31f503181c60a82817c04506c92f8e30f84b496ef16d421884e90bb11d9e21a8dd48e670c8c5bb8ad087370e6c399876696f30dcc2208ff695cb2f8c572827116f123f612c8cbc8ff323f43fc44cb8b52132c1e7502d880215aa815ce2d1a2e0f2a202c09d080a0f2a814c52b0a4a1622791c4cb1e45409e1d38ce6a04b0894150502383de02b46c850218652352a5b6c26f0b6e2db46574f919f221c5a80fc2870ead40762498cdaa03711c480cc08909013946214859a9c9b15242de4e4b8926233e2a7836a83ab08040e541038a92394207ec0fd03aa040a0aec15d0dd51d6e3ad88dd118e1074467475b9c9a) (q (ReplayFast.packedGroup 6 0x42c46c250dd8946127c276846ea1b72e4c5ec82cd165940160ef81c681ef0b2c07b4bd186662f42343c41f0d0d2dee20e900493e706fc4f948fb91f62d0e1978b7a85030a045a141478062051a7f8c48b1fe123f629188fc8d873c6436146038906180a696c52d1a592d2e13e8b4a9b03039c6c045138d5e144a69ac4291a692cd61d48b34a1b3020403d8022868b07bc1a2417d841605f200fc333003d217642e82f512a9261e5768986856306241584e8194d629842138822983735cc64b43eb982a0fac60d4d3397ae2e8c5b886fb15b9313662682f505e6218a626c89918930bec4ae4bf585f6223a571cc8105bd1cc6398835c94bf010452f43e987d22b8c6998ada87d30fa46268ba087d30fbc1f48ba8852b30243a5829504ea09341db85ae930f261c17f885e94972bb44a9c85b12a50f865e98add07c22eda3dfc33b0f4a1efa4f8c2f705ea236245fc2f5117d27ae7ec84b4914b27ac44c82e5114927ae17682f513e1227e4f582e505ea227a500c2ed14950ac6158831e925f24bc7408331140124be740892e97db2fd460183db17d90fb61f68b1118920fa460d50d7800e171c27e42b184ba0ac418e50d5990612d27cfc61f20852bae7848aea939321cc17f89c89e1f0bfc78746278c4e1a7278ac56b16313b5e78b8f310cb21a721c5cbc117620e2c5d140a181420f2a69cc00f18d63c5476b8006937302dc05e802286df0dbc4dc4ce39fa637a25f3c6990cfd00d60e681cf006a338a5e1c1e3014a3202479c4dd09d223ca5c4c327066624a25bdc3270666243a4c5c31f03123ec418d496f935629aa477c96f11d61394477496f89ce25ba47ac98b09c623d2576c2f305fa0012574c11d12ad119623281548e172b6c5d08bc916522e243858bc294ab34e452a4ad3804a04d424f43878a520e1a1bcc3790045098e2d5826284df2ba4139826f15a52ba6576827116f52b465688ae89733153c1b34ad187c62f9a433c85705ee219a399c73317322b42522ca45117e0bbc44f4eb59a920012522c2ed05fe2912751cdbf0419291e7cf8a469b57042c75a4313a1620b7a178c09f06250ba63a78cac85cf0bc417482f905cd0ba6174888886ef3a8c1bb8daa98d3151c6344eb5820a009463b46518a8619747de43218642194475a50d38a8e35ba2d1c5a30ce63c5c336863aa1070fcc2de4c3f8a82420a1ecc3d9187d434681890cf8d361a5431d4fdb8abe3f6a773c6971dcd341e51b90109913341c31c8621047121ee05b8c8885d30ba443d43158b560c52773c5af2161195e32b8ee6a19b396c865c5510c79432630e823881973d0c06550c78eae0eca680cd0104710c5618a8262a17f42fc7d8504d8a46086a782cf05209a235a862c70d19fd2c5e5898631162d064e85d8f430325430e10081c8a183380458c50bf85b2092a85ec3cd0f1919be331866ea177043c08381e8a17342c434e50b78f3e112a85ac52b19a542b61c28b18a13b1ab47f04a3384260854007909c8c471d0c311459f8b3e194429846279466189c29848078f9e0bb44034f759eea2a02063c03d018d3ad632a853096ab2d5455c4b05960a2a025a5c03d1d692d0e8568cac959f04d4669466f8cde1a72564cb4316952b165628acf07b62b22526c8d705da2932859cfbf070542c631486250a6113560c784d4a15f208485745a98b521a72857c433105d392e725863c97e32fc476e50ad8a4639e2855cd5716311d4e3a9829ca1531984336869c871f0e3c5f650a798ee36fc0524f319e2e18e23f3c0b1015e1f9a57bcb131e622bda852ce7d0541428e6228eaea1430284717509f8c4218e284ec521046d426e164800496ab05c45aa509999fe0eca329c65309f9425e123814ea12b07a46408fdea1271ab433d49e18a9a2782848cdf1022d423e64081e8839707940f081ca9b6706ec0d881e8845f18ac1f9416d81c602f40c28c171b6608bc6358c8302d90ac61588530a11b3c5c64f508b8d5a18ea844c417089527864f085bc8e8b00fc06341258e8a0492843cfd30a6142164ca8e50a1073fac2c450818256008a83fd07f21021f3c0a187cca10304fc0a087e4a0ff1f6c407813d0fd141f65df867885e3001417888789ffb323c4fa4ff984ba16ba0b6c12f02d92ebe35b82e10aba16221a6cdc51c090d261a4834d175d182630486009f6308c415b4a0994123fe42118fb09ff328245148437144d2fce2d483d096db16645b64a09942228242128a0e831b063454ec18900450e3e54e838f17e52ef62468ffc973f39a42a58ff896032c041e9cb9f177a0f4c5d4507b886e3592226c0e901be11326c0c261031a360414f4d8b8d5e362a83cc4ab098e132457dc69d00b62bea3e5c40119fd1b7e13e8e488c23107430841478906051c36f87caa0ef00d415443cd879a0f2c2d484d2a04f124c81346019e2e18ea2f1c05b07050b461d7855f0b15047e292858a81ef178c168811f01ee180283ac52b0c2941ce12587a29a8f003c6a347d185ca1f42838c547048e3272836c55f070d216e17982f510b541ae2b0858c8c070b14301504f8ede3214809503f83fe166a81ac52d0a4a16f2289c4ef0a2529ee27f8a7a8087123c02146238c460594259502587ee2ea2364c6c91bdd408e30f863aa02707f407f4dc98d623722104c4e904113a4619189aa80b7016c7484d4d8b02) (ReplayFast.packedGroup 6 0x10745e0403b829200ea2fcc5270bf1135e6a38d98831f063c26b4fbb8d26189a7bcd001038d00ce70c80328107020c5324ee99f7e37da767c6af1a5535860718d171dc10e0624d8b3708dd015e68b805681d73eec07580ef0701015e02b856b0a423ba2602c5410cb219947de4b379ef2128a52dcd61001e324a40fcecf1c090b0e1618c0516ae0b045f4481d99fa0a6a166ca5b103e10d4218881c858b413c28042c385860b3416242c3966e0b0c59c4bcd8f4a1282417c4a3093604b60968cb48f4320bc1da45158f421452239cbcd179611cc5d14ea3988a3a8c7574129997e049c09490ba93ef27dc19489109f03355c35c8e0091cf0c9447340ed8822103c0768f8080af345c2b58cbd00ae0a6a213c0411775107621390af083917e67c28bbf0bf1454e27d8fe2802b00548a8c1e503c2071a204c3b508120eca751c14902963a8a53aca7507693e5e14e8cbd05361a6c34c8cfd02563e5a837ccfd053d400e04e8e2e9f4b31e40a88c8102560b8a71ac7a51cc241bc731460397262cb45c58add17b2180c5d14a7594ba0eca417c43f213103a60748416905b17dc24d441d94ea20b420e882e8ddf171437740e981d2400a52ec3f31f4a1a72206c40d1c69249e192892694b73a3c52d8a5c8e731a5439c514f98361e9247ac8f311e9149e34985269a07340c71a514d854e3e12313c62709693bd62a091129bdb453435c4c79802237b262ec3b518f20eba62bc55d20b530867508c2492870bfc44a431783d20c5c4a3435b92861fa41ad893c88fb245c50b84e3145911d662e8c2108fa11d2610cc57184117ce6b98c6506360c642f98ef4a29b31946b987a4a20702b407e4ff588ce265489b46bb8d76012a313c6970d36189a60cc5a11fe911d623a8c18a1973efc298503da206432c81e514b800a0bfc44946ff8dfe2a9c1fb8a7e92a3254419488e489af193c26b4a4f838625a249dd14b05ee0b945274825904a02ac49d514b800a0bbc4f74ef18032379a53ccbbf0cf5206e7788a788fcf1f9c40d48d991b20bdc44a47d18fa2201a892caab16313d5e81d863e8ff3092c87047e78fce1fe255dc9ab114903c600c80f11edd23ae89288eb01561fc2551c3f5154522fe7ab88bf0009120e5468483157545265998b1f04e22b0a8a3c74f0eed2f0e16e82db2162079c2d08bc2a27b079c5e148dfa27a0bd446f49e5935627928a2c64d0681450e0e78e45000d45066658d73014144fe292821aa27b001417f889891bf0bdc46f513b83fa07cc3e64d4f8cee353a89cc60b0c2614c264bc0c301763612531ca63192d3f6e00d82ea9f5f1adc17549eb9fb614c47d789eaa26f3f6423347ad8f5a2f5a89ac09904be16ba42cc03d1925116622c849e85d70bac42c494f88ae12ac631485990b2253a899c8c922631f5c21488c0a25f44bc05880af0fd144be49c80ab104512be2578ace95ab02ac56a4aab8ad62aaa875d0eb17ad44b66a48a6ca2571a7475085d28547174400480ef054508f654a823d16b92bf657e8b2ca2533a842985127a1620b82555ced106fe2aac2b382e0a24b02c405787e298770f6c61d512380260d9a583c01700322c1c02d5121a1620b7288fcf33046544762a1858a9a9b35342d5c5a70b56181253bcb7b14ed222e1b6876c90b30bd442c42eb85e60bec175888aa2373434220851ea23318cc64f46d58a9e124c1b140598d721b5425884b30ad2016288bc54320d5438650290e0a22b171452b51138abe1632888c0e31b49251e7b782b890ab251c1798854a21f3b3435b510d856e1d0c82250e1829e34da865c4350862204a601cc03180217545fc4a75886a29d281cc431083a289a212c42520c5242e2e285c3121540960a181411089405e3328659217140160f190049f4710ac51f44c98946132424f4f47831e135a773c5a91f9d2e365678b50837306e40d781e896773dbc6c74b238d363b9a4e1c2b9132a3a22162c2c51709106e20d89c2828f2c8c5c68b9b028e2e1239fc659054e1cfa564c6b1202d21661728858958b2b1456483e307ea2cea5f9c2f317e534de31e886698c716a41e4494790d20bec4a34bf385f62242264c4c908dd2e962d483ce95af318c56b90251749299653288669413433c7904935912a0bec4ac48b99172282c09e89348843282417a842094cb00dc64990cb1a6d298e81c84a2916f26547e945a98b4a16a2213c42714c51d467a38750904f2fcc74c8fe088433e8c45b88d108422372410d0e1006200bc56144279042209c2138a64a217442c21a841d1019442e40a841f14512fd650a8a1f084a287242ac2f510a9254e51f841b1451216e4a9885b17e9219e5768f0f10cd4426307863c826f04ac09b51078fae232421e88c6a20b18841f95103943e202c21e8a1ca2032f5c5db83e315b943fe5e08bd707de2b7287ec73f0c793cc62dd8f30a1f71ab47984603833a180a87cc6ad0cf943de35686008ea31d4434e4cd399a62d4287acba315ba0fd45eb50f389e6073a878cd17198e0022877c5290a4616324bec75b05f625f2537cdaf04a1298e4128a63085229ba876c9bd068e26ea0c8ce2d03223812875cb9304e62b7208fc52b023d315e2398c56a1d32f645d1847d17a53b5e3568ed6a1cf14ac23750e59a1a1052871ccbb0541438656b802d1649420e2a4866521053fae2908feaa1bf))) (q (ReplayFast.packedGroup 6 0x2e4c135854d0eee2b741368e3116e13a561c48e951ee1131e2638eeea0a30ee4367874b1a691a0631086cc8aef10fc1b986810aee105247cc359174520e647c88388a2b10fc1b9851491f30bd447c45158d2a1452825cfcd21c139362d08e4ca07f01dc532503994ca046a807d00f07693b666aa8ed897e70b742f685308b5316a4895485d97e6217280bc59904a53f6e7ed886693bf277c17688809a5f0d446978d629fcb28fc17a88dc9f47231c17a8a1c9e8b020c21049ed85da0bd44f64be78d2a2f9a780c541211a385a749c4ed08ae3f9428886971e011f9e3f38adc834f07bc05681a69b6b03846da477f8b8a40fa037c06f0efe15e2605c5231add24ae27a80068ac7270441743478ac624ac4d74327868e241c19389050862418a379c2051d25165e5d08bb517922ca45e38b010b2e1bca4e3c20501ca110c08d45458a8a0d9a4dec3df181526ee2de85a1223526ce45e8431117526c64d8842d1f4526c650e8437143d24ae4d984311361071e10081c68ac726ec49541c79aa6071a066c563019926ee215842d138d24ae4dd843713792406244836a89f313e4002432792020ccc193892a9e6f2f4c56e83f717ad3cc61868fc6967f110459f4e558aae088a231c5a908c52afe2c790ef0a822a6478b905a823f047c6f44a598c9a1abc33d43859f7e0e124fbcbb3146e2962493c9f70662249a543d0291bd129fe5438a7e950b2a141fa8abe9bcf044c56b900315b131863388f3098570cc44cd42b385660ad4009913e9853199c32d869c93c7278c4ae4c279e963cda4d3c54d0b7924064808329134d2fee290907497eb2efc87c4b6d98c22db4614853b184d2db629a853718551cee1ed8b6c8de714ec2db873b0de5283e2188a0e97533dc46f38fc087b30fc41ec40a1899a02825bbc7fb21250e1e00b8386969f2674578c33312392b465688af0961b2c3408b495397ea40e44a94a9f9caa2a7a586cf4502252a9e6bd8ecc936b17145bb461187aa024220dc9b50c22106c4e34a9f923a28e42718a1c951f35ec08949ad966225721f2c3e5175109be13789ac833b2c345a7819d17f529f654783f514f9097e89a825f051529fe5538a9f07c629fa22dc01d08b64352311cd710c453d9e3388cec9e23161c1da4e5f844a3572708c54d1c21371e1f990ca9a0340d472f4ced8cee049a3fec7fd1a010d3e1438203a09615242dc86590cca0d3c2e7820294eb355404445cf9f9e3c5c2e742c185822e4a3fecf1106d50d3e82585b91b8e1ff466d860f22723e942bf834f04951ff66e3904b0b7215243fe85871e2e410a3fecdc7209616e42a48a750ffa091c2f68c19a24227d253acdc7209629d4676834f93ea083c144827f0b7215248588f6705ba0d3c0b18c191c9d29d633286590b7215241258fa503a229d2160cb2d05822e2a6e3c5b920961e8c532854910ce3f3c78b857b20a20bac80b8f031b8d387e16e89f4953b0c6470f8a9c9e6b3cd4002504b824e16e42dd90f6a01f41b41d74e658b724232304cf170c7e15ec304437586ea439204ec09d21c931b61558c6c9a1739946858155201d3f362c3863c91af233446b84290fb53e9630586590cca4532798c5b90cd63cc2019cdfd00653e3612891409bff1abc7c644658316119214cc5a70531058635381609b4b1a4c85f4193821e064a1bbc52506ed05b605b816c982701f485346518cd219425c4c1f9170523fe04c8dfe9003426412547fd8a8213262bf8530869f44f489341e783ce14221a3cb8911fd08be05687fc828f0d1c8764127824e38dc09381471ab5079e0fc913a82670adc15a81331995051e2d88127028e1d5c0f390db1001079e4fa81270a9a436c0a3822f0b620d3c11282db03ce4292117c1270a9a086c0098e310b7a1d5c81a82b91996412c11784c890032cac40049fd8d5e13bc6094801922e266c4078a31225e07bc354833304f11ffe0558996886702bc3f24299853236920a3cdf1028d0d1e3ff8347086620023ffc7ff086a271a0a3c1271c6e051a27cc2ff10d1051e0ca8127206a0e240e790f309f6153410d87571c62004c6d1846d05722d444d48146855f42bc002420390ce3f344fa41cd91be3df42199010824f0abc1448127040613e438481cd1fc606040208150824f049c09580051a920e9c4fe412b97b20b245c94127855e09fc14485bb0b72049c0028d491a5204ac020907122ae3e944fa51579b4613ec71a8beb226104ae57e8b2b22a62252093c27f05120abc2dd85b921b601040938da309f638d45f5831318e5049e0a8812b024e44c618989f4a0c30e9420b4c199ae630646de4d4789d24182157c2af10cd0b4616883b4855f44c486d820f13ea351c7318cb51b1e007411682af1f09167e2cf831ea26327d47e685b1069f40441a78f7c9f7743546418fba9f1f0b7416d8ebb8d263e3a158c2b705620ad267dc04119f537b66f687168d4308b4170434f800a3aec3508f35069e42be17f88789e6b0bfc41e47d98fb244c23c1c54b0f06454a72ad0af1ca936c66d88f34a2ab328439550af89ba13a448d4411882610442e683849d1f113c7474dc9887e3722827c2a71e213746827844e81db087c6e880ec9d1f0b345e04c6d98da008a4fed03d17810b3674782cc923324644fe40e9873e03a42255089881e05227d2d0b11f49413e1cf90888293) (q (ReplayFast.packedGroup 6 0x14a432482b1182e1ab4028867f09b20bac03c8d55114a229c5bf800d016a02ec1458e7f01f6106451b89ed01862cc207dcc0315e627b4061c891064a22b205dc4d90a520ac445388a5014e030406180bb036206ec0e080fb086206045e088a7114a0bac2029095049601845f782c1100d0606580844b1a1a047e13e85ae81f727b44ef8c870fad039e028803b13ea183419f8dad016a03ea03cc6070c1a3734073833f197636b43568b7f016a40ac03c80fb83a2410a03cc6491a1d00ee028800d067e01e427d871d0c26366c30788671d1a03ec1168bbf0cfe047c06180bb00762b8c775802282970abc17b82f51111047e19f805109f6366c006915317d6052c16f8c6d1c6903ee64b8beb05c101e605a904700fe355446f886700a2003405a811f05a21ae41018079014e030405d8f7d202232042728359117e0d2403090d901f606040678db303d231440da8f9a8693092c1da83b319fe1f2c2048db31876316a03cc2d10d72080c08f807f10ce014400680b500f205445dd8d8f045a0914705834880f3080c63f8051001a3f8c03c901086930d2485688be86931e7468342d190ce083c43380511bca0844168834908ce11a400e8c8e869313cc5b085e90c290b4619f8ded0e2e09f48798c648407083c433411f801a2e8a03fc8d913e20bfc002407998aa0fd41f383db00fe11e45a68b4900f22b2a03fcc47161e30e403cc0bb036206ec202908e80a30cfc6aa807900fe047c0288447089e039410080c1030601dc01a8eaf09f64002028c20300f2047c03f800d016a16e42dd820f0dea0214029805121be0e4444f42039aaa01e408f820300fe02d419f80c1030635a403b8cc31ff63abc06f867118c242047858f50840710642108ff30599047e532807f851201e46aa807f089e003405a85bb0406047c64e8fe2840716e42dd824b03960e6445f41cb8d5a1cfc87d411f80f2355403f844f001a02d46308399149501fe03c8d55040203045864079867e0d3c060811f2146080403f80791f05047e1a78083069e0cfc060811f0cd614fa08fc11f1c160d3c1ee80c1040202d42dc85bb067e044c7668c710cbe010464e8bbb04960c4c79f411f869e030419f8ea2801b0cfc006838b069e030408f8d1314863fec59a8c44823f00341c5834f01820cfc8a891531bbe3d7a006c2d1023e153c28c800d06d6183c060839f1aaa07345e0400d867e080c08f82d11bea072c2a7836b091a31fc5f380c1001a105461b8d552111003608f854f05a20dac2468c7f067e080c6fa85190712183c05d80c1014e02d46aa84190752116c47f8e2d07961a7c1fd88df0692365c5968bb1152a2f545e58b710a123df409080290aaa01241b8820b0ede1d04642800d01a2404a22dc2d1023e0cfc1018df503962f9c0608d551ba10b46101915319b509a665d826884071afc08fc33f0e3a336a05ac11f067e02d4168845b0a8a071c123820288b70cfc08f80b505a2116c2a2c6ad0afa160c53c445b867e02d41688007051639fc6528d550a8a45442d585970896116c66245ab9a523d7a2cbc0b5067e0b44652854522a2001c1458e7f0826355420e871d04d6336c2cb4545867e02d414582d1000e39fc6fd8d0688b7418420942d1867e02d42a28d9b023e116c5f5824705c20b442c389f488b7047c1688587067e02d42a28d9b0b56080a07fcd9701fd0de63d9845b06f116ae123811e8a8b047c27d82d10afe161c2a18247145607441c9cbf313e90b462a180b5023e0cfc1358d550a8a1ab42be8b7f177e19fc2d580c1017607040dd8cc5059a09243078ce70c66181c3568605174a3c0c6c1839305a116ae2a280b5067e047c2c585ab051515162a185890ac2402419f85450bbe2fac2ffd12713e9177e27d8a868a8b150c2c485610aba080e64b89f4816b047c19f85bb0b7202d433886650cb215141018fbd0b17181c7e44545818234a429fcc711ebd02d62dc85bb023e0cfc6aa80b50402030469483dd1ebe2c3463880e50b0e197c3358fa9081b42e44fa40b5823e083c05a438b8f06357a05acd55067e080c166844f016a2e441648bc8816b0e2c19f85bb023e15f45fa85b91e2e3554101844f059a1514144862d1f92177c82d86ad19ea09ac0ca8247049209fc05a829b1f2e454205ad08507f62e845ad8bc915b62dbc29f85ff005e022c3c987970ef21b2c05a83d7081a0e4c72c8bac87170cfc1018e170aba3d3c144905b067e080c2a28e170abe15846aa844f0b7216ec5f5912707162912168cba116022f1c5948bb500623ab20e3c69320c9047e42c8547023e32648a9411f9a52326419f8c930022047c168855f0b1a162c5df83a50d5a071a08fc11f0c660cfc0e7865b0cce19c434e8ea11f5a3f3a168c33f05a21ab484586970d361874732867a85a30cfc8a890f30f463554603858f1e420f3c20b82d12146112a83ac6670cb63f4c89441c7838e080c33d47839cd21e0a1b5c0c306d541c65fd8551210d418e003867f17f615445df41c99cf20722178c67920c619243238fc883930bc40e4417f9336203c4ea8a2d146205fc4fd5063861a19e24b0c96105321a726f7cdef0f0a30ba117c22f136d12be25781e89a0b060c53245778a1a128a28ac5150aed13060bd84c084db09ac10b8d0515fa09b433b867317462cb45e9847f17b2128c165889484db) (ReplayFast.packedGroup 6 0x22ec663820d1a52205c4fb40eb844e05b40718245041a21ec07590f11aaa3b8a130c63d127506161008183021a3de20b6c185067a05b20c2c0e320621a6c34a818504c234a431c807e84c30ba4106418581c60a6c13090310d320614100831d1ede31dc10680bd0e9e086a4d4c32314ee26a453d832302db360410080e302da305c1068f6f18ed29ee53d8333185529ee41c832f122d29de0719031053622ec65249ef85ea0bb44f74a01910601fc500897501c6160c6e6861b2115280603f888301c608446e6861b1cea01fc4ba8882927325c449c49d594022352441c88305ea2752539c0e30ad6015c818905d04aa2c1c739456d87722d22094cd9b0ada04a2538c007228a19e24e7cd5704950c2e4e7830b02f224fa4c2c80f14623ecc511497992f226147d987f294b72b5c73f8a3694b310f44d5497f9b42115c4bf4297852e3f5a4cac9951fb1119600e8a2b0c2a11941e840f1938600740784a4383ea348a099c13319d526e64b88f2692eb1834303873e898f347c11284c7206125ce44882e5114125c60ca8971118640944484971827a04fc50b496d8d5a183c81142ab80260aac571496b9d420a9c12547459cd20d3c3a24965848200124a6c28b1c0a28da4a4c23b14ca2e9a480c02304b6086a42bce010d7233fa3c9c23f04561e4a40ecd29022d1fc64e08b188f27097412d90de8c8b3944763453f86762962117d12f045e20e2034c55700d1062612a8d81063e06241078023044e2072120c2410a7d0a965e28bc91c1a2ca2127c24718d10796135824f020a0394071810703c207943cc87571c921ddc12383990a423d2c7ef82a5076a22fa152c30d2139093e1358105228e1e620e9cc850ede3f120c3c33d129a25d44a489550b8a0c8c4b58d55049e074c4b986451ac625c43928d9518fe061c60482650f4a32ac148811d16ca1fc4067896d054a0804743813512ca29940b389b91d990eee15b874300320eec499477b8286215a318c63116ad1cee2a98c668de318ec2c445398a721dea359c561223d188e750863e8af318c412185788a37188c8a744c5907a239403587e488ab3fbc14543958a7a1cea1b8c03d04fa36e2037c395009201ba05ac4c5181a02d2149ca7f02e22b120e0c5c50525054e1228a64825314c45df83f30cfd00fe01f8c3d07be316201fc03f187a0f6c60e403f987a0f54625803f0bfe2ada01fcc3d07c62c4c01f8371092a0704094815286e330f45a9855306e10eee8228e2686e30f8c5898519073e30c46fa803f120214641c48c53009200a41a5812118be1e4c3bc86f108aa0eec1dc86b30a360dc23c9c7931c2a3a9c600400d801a1d5a504c2851d910dde296837682db08040b6405d8ce20172260c4e1098123fe35788fe82c307f40b049f18a8644623d4c69b1b4916962d287a893c338cc7ab487b840221ea18bc5f5062d277e45d8cea8d771aec72c49619f9e3f1a494c60f1f8d23fe3258f7e91d71ac431f8ac921911fb61db8c6e8d17035c0bd83b9034e1b8c3a5876307fa1a2c5b9458591d620e477687ec813b0f3c04e83c88993161426448bb84fe17762a68e30812f025c2ee4889855a14c411682b68fab038c871426d8faa1f2c66d858704da3b0a3ead0e10f97165c42e87cb0b0e40423e5c597069e020c42e85bb0b72092c0e590108f2f1ab42e790fa8a3f40d45af8e510a3d1e162a58b590f07343428f47418b3a174a39fc0e31b99159e25a84b30ace0e0a38ec8bb0faa10f445e46cb88e2334a304cdf9098a14b4202846d1d3a04d20dac54703690f0622e83c08bff154c72945e98b4213147528c0d003a19ac82c45df8a823d3c62b85888b5738e42514597940e0bd445a418f802202640c7455582ce0b6a164c2c91c8a37c40d68cbe8a7f2e1415f8b9a859300ec65f42bb87122ea2120c2bb05922fa2034c24100d2388a263c257052e1a6c1078d8488f307740f2818519f5119e10284c71a55116e311846a88b32cb423f8bd2881b2cc450e409b81362582204c40900ba153481a85bd0b4234c43ab8380881301741ee85271be2020c2a681171d9a12dc1cf8d6f09450f7671c87571a9d0ea60419090864f1d6c17f83a880bb0c9c02e909700ba0c9c33585410b7218241a9c24719c90176041805d1eaa197c3358327054e01747c285bb0b724424144827f01063b3422083531a2638f47978800871727d443390b9044a26521a9c441054e10344ca83530b220e7c22c435381060ecc6bb87a280bb020c3ab83b30eae40d433583270cbe01741538083076a2cfc2a68dc713c218ac11c432787ba0e2c33b84fb09ea020c204874f049638c473e8b5f06a63d642d8808317260c9c66584159be23112204d0e107bb16ec2dc866b010618241448ecd0bfd0e2e1c5808304960e9484843a994e229cc53d8a7687170e2c8848866871715042af8a09184a3994870436b9dbe3b5a1a4c18d19950b461688f0d11c90b4609e8f38858333a43d842b18d5a435a157c2af12520c9448942af86520cc44fc42038aa600e20f4d13d16460b820ddc03b011106d6123906a8303188473a40fb848e296a073c7010e420cda05acba5003a4162046ca2b0c2a07442f590d480f3023470e87851b3900ee02880b5067e00ec4fa86ad00f2419a061c3b308020ed205dc9e905da223203cc33f007627d4303860d01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7278cb880f3355401a841d09e61a6c34a8c63002a19d40ca844b00f103863028ce2817b02f45e383e517b902f61f583e718e9005601d80bd029e00540e184fb084e090205ec0151c6e434c05e818681372abc4344015829e13ec27984d9002a00d46aa809b0cee40d486d80e1023211b4009822081c328c44418a171336203c51780af190d026e04d863d035a053a04dc17f01c2053c04d8587035903860a780351aaa331416680e0835b13ec66d8185965601fa0bfc14f030a0cf41918035002a13ec279817f19b62caa0c2d0db038e06142a381879cea3ad20c2c14f09f6336c01a8d55002a436c81e84f304361ddc0088d97030a287c50d8a17132e28744e8880b0d4e367c26d4185829e296c51b87330996424c575414f829e026c0c2818702a2003424084a31275061e3ab8015029e06b40c2809b006a35540c3866d0cc237c4110899f0566003c4b58239114a27d41258587114e227c21b844f0e15061e0a7854d0eee073a0c2c14f002a06143ab8187035b368c19e8283039d061e0a78481030a153400a8df10442073c74d800f002619b40c38477035a0ae42969127212e322403f41ad8902401c03f41878f4a1c5c16f83130c4a16840d64185829e026c003896902a2003419e8481030a1ddc292803d030e1c5c16f8ae300fe058c04c84a1035b365423741878f4a11dc03f418589023a6c03f8bcd05bd053e71b81ad013605440068ad72021005600a809b0076053c34d86951cee172c39c8187030a347c26882250392340416e4185829e433c4fa414f807606140a741878c9a39c20c2c015013634f411289690a4e0cf43a9414f93ea053c01d80150136054431e833d0ea6091c04d41518d5a0bc20a7c03b002a001c7f580150a4e026c4fa8bf50b0639d200ac1510306087c01d814f09f600d46aa8195083a336c0c280791fd640d471b854d002901e65798bb517222e845e38adb04e601e20c2c03d113a37c45a58cfd194d060e2798e7f02ab345c6dd414f829e054604d80351aaa33142258e5f1f9a27d20a7c677038a070c19e833f064613ec27984d9006a35546a8841d1b76336c579840d01c32f241658b28817b293c0e340b793ca3b0a04dc03b1d56026c01d814e813700ec05b833d01c2026c356866d1a2a084c10a80110a46099c45491491c1a2b9204dc0e1016e0cf401d80bd0eae356c10982150022004c291852504ce4524572809b09e613ec1e7846d146e2d441658a16813700ec1098013016e0cf410a85250572004429182670a42003c6ad8757017a026c01a8d551d3625a41718cb91a2e1074225870a813700ec6ad809b016e00ec73b81c509e61d5c10982150022148c1e78a3710b9026e05b803b1ab60544331815501360a743cc89490eae2b5c0c3409b8d2e0c5404d82a082ab00ec5194151807602dc19e8d5b0cf21a740de81c509e606cc0a8856918d608da0a8c9490eae084c10a80110a460f3c1338a37053a061a08cc75716a1038601d8854816f00ec6ad803b194a02dc05e9151053e1d5c52d885c817b00ec3cc40b780761e6401d89dd0e66215201ac035018239240a880e1023200d408380b7017a04340608201000e39dc19e81af05021ddc68a8d3b0a4242543a741519be200d2070c119006a041c05b80bd018207146d98c811be2392403ac1c7211627d201ac00d023201d401a84f303860384106803b080a38dc0a88733181644420a8ca370237265c17a886e81c301d401a81c309f604645328109030900d601a820d18e20cf4100833f01be038407180e51d9a01d46f3811b00823aac8698cc11ade297c12589690a4232e208dcd5501ca0cf419f9035200619cc6ca83dd19b211d407589b714d229545354035823234a45328077040200d419f810900ea06dc03e81511c722b5c6609011061a24a203ac075218634146224075823210646aa84f309f6046c041820d188a428c2028075064619d451b8b2b12dd046e27d82011aaa2c346948a6500fa01dc7c18675165618f403f4119978208046aa811903ca039481c811b1396060c0d781c500ee039405b80bd040231dc6118135082205542ed418380ee039405b80bd040236ac0c18c2303aa104427985db96d22d1c2948df683cb3554100811901823d1420d81e50235046608b811901ca3d121ecc3d90bb511fe5508ab508fe2a324bfc39f0a3125662a1855f1c351e4e7288c050cb21812259ce930d262562258c4b11d7612ca23cce6117fa15446888e45008211e43c98dbc92b31a444bf4941869e393249cc6b1204524c6017853d1c412356220834e87b30f644de8c1e807f00fc58d48cd991e3e12451d0cf0b3a3f3a43dcef91cde35ea205c931226e102c22446dd98ce0eca0b6c05b1c6505960b28d7a81d705b4075463989b23b3a211c8d518fa2502075c0eb063b217c17a89588537170c2118d6a82db0bcc17d889481d7220c500816d01d5098649c86dc82db39747248d1d09a221c2075ca01110605b4075881d0c720982075c883140203ac14d822510e10a6e0718371053505b607589a908320c7422188330c7229340b685b510f607dc1768b7b149121ee4248d6d119921c64f788a305ca2252419c8c305ea285a18ec9a908320c7431cc22521a201fa18ec9ab13a905b64d082ed10e103ae0758fcd00fd03ae0b680e301d60a6c4198d6720ba) (q (ReplayFast.packedGroup 6 0x21ec7b8889e84cf156c6948d1d0ba6169c33a828a822735ec089820f1b7d0596766816902c9038e34a838306fe39cc00c848b0501013e10284430ab61a5469480e304ce09cc2888269009e0e0c1bf8e73003236d43cf8281a0f24102134c2990dbe3b82027cd291ee209a42ad8699036a391475f8afd10fe22d445e804f0b6a029c01e8e570e0a3ac44554273a19e151c78f4267840a06c61338f6081c709a410284430ab61a54694851101c63a7c5cb81b10f5a26ba134c6950d360fcc5d541b19ee23a542f181b11b69038e54a820508861a6434a869b01e63114766811315ba2bec0718463004e2ec425b8741176e2f5c1f183bf06de26ba133cfb9204e433a027ca370b4a0fa2026cdfd009e0132130c2d1106e1dec42f42378766153c36e421f89363f641c0421588b22e8a109c8fd21bd083634e864f174906e600a80c8809b01340dc42018c1a181c65d909c83cb31947f841d590ce00540ea895b12ba257c218894b11ca13a469f87690ede30243c3864b0d5a26b40e4835105d60c8c2b78fe11ae606041268f0315d107564af895d09ba25744a586a7086214043b7878706a20bac2b790468393254419888e6837f0a2c10d41ad84d61ddc39940798d5e3e22016c5ed017a06fc33981c9035a19d40d780791cae045c1d3802c837f395c3ab80bd0ce600541a083031c8e06de2388d32835f19cc03c8083017a06b430981c91cb502f62f681bf017a19a432e85ed035e3f840ea82b6835f19cc334860d0bda197403c80bd035e0794100820d036e053c502420d8c1a02f472d41e58bda060c50241b7856e00643a18eb317c60ecc7df853107761e742d741af817a1d5a0a7c6150c42060c82140bd8bda0cec15c8013119e17b419d82b50cd2197405e8fe1037d02f62f6833b0572006400e82b50f4a1ae433a905f1cc20cfc03c8673017a150c4998083029e14bc3c681ae817b17b419d82b9003a19d482f82b50f4a398419f83110ce6185468680bd036e42f40d741b78bda0ae40978019056a1e9435c80790622053c85d8083201d01e62f681b70c1a19a432e81e51fc2343400a86750ce624a41068089195a40bc1098ad706761e9482f8079035d084e3108cad1cb6410c0da910e841b06dc30686690cba07947f082010bda343433a86731252053c0d6821304d635bc10683031556116c2398d32842719cc33a81b70cba00544948479041a0cec4818b2c841b19cc0d685ed036e1834334865d03ca3f84686867512521e9482f8079173908062f6830f1c52007413441e58bda37cc15b833b03ab004c66041b793ea15442f681b70eae0cec89182b8836f19a432e85ed0c2a06dc0e486510436396c0078385039b2c6445f41c9867639843df402d81e60ce413d8add17ae2f4c5ea8b71165a00b41fb8af4836f17b40db81bf8aa218520dbc6b90f4a0cec2f686690cba35c4315811b0c263434859800f198102ce4108b33163e2b0c592853d016506be239826080f319d433485ed0572417c03c41ad8bda06b415c80130a9e19d433481bf035e143c21f8366835f17b40d682b5036e19a432e8fe1039a17b40d682b5036e046c16c81af20e617fc5e041bf8bda06b415a82b9036e046c2a7801d062219d400a87a506820f3413d8b22836f17b40d682b90026233c33a814f0a9e17b40d682b91a1a417c00e8e990c1e06da0dec85305ee20f20dbc3e1202106be2f681ad0572004c2a786690cba00540d78cbb1a1a03c40db83a706d2183c7de41b78cd219d42878206835f17b40d682b50cba19a40a78fe10ca20eac1d38e8b1ef906b619d87568307161c6f4414f802a053c19d80c8829f17b400a8f728233150c750858c817b19a432e8fe11e06209a03cc01d07a2209c2918464806b19643328c20802b00d401d8a05002900d601d8015006a19c43398e451be2073a01ac01500f2183c05e80351aaa053c08c8183039a26aa0c1c03b0646450a0a7c01500f2183c6aa88de823719a432e869c80f3046c05e8079007600547248551001a396c10d914315ae004c334865d1fa61a7430a861f15fa384c23988c2823700ec7228014817b046403c80150cce196c7e9867509f600ec0708551001a396c10d8615001e3f841258f3f030628dc875811a80f300d46aa814f089602f40d6814f00f200ec00a80351aaa003456b81af0367183c80841af95ae150c20e8e451cb62ca47da8a9302e2230a05ec14f0d2a00d46aa80bd216e052205ec015035a053c03c80351aaa06bc22580bc835f150c63340bd97ce06fc05383230076005401a8d55017a22745cb8d95208211cc7408a6114d630b441141ad829e005403c803b0d2a1a6c2798c631c9219d42ad85430d3606b408d8733048e169c2c58392835b28dc8138fa6829f01e400a8543007617447818d0d0bda305c79d814f0cea04640c3c73315d5053e01d801500f2150c68685eb0ab6172489c8f031c8a00340bf407980760054722801500f2053c2f685511a19053e00a803b0aa2396c10d800f023201e42e885cd0d3600540a7824b0cea401465c417f88e601fa08cc0150076392203cc03b002a392408c814f19b601e20a7c0150aa200ec72286990d2a1a6c6218e9b1cba33044b5824b001e004c72782df1972172c3cb89f4823300542a8803b1c8a1a6434a869b09f6373c6218e9b1cb6086c4b5824b001e) (ReplayFast.packedGroup 6 0x153473e854d002a02047ac81e100ba22ec33b865f0b62416c0a182370c4a36c44dd82b305e2241c131827285e32fe4193841a85673d644e48905064e2fe2139caeb1706109413988c0846f08dc52342638b861714075890b132233cc4f340e381c622e2128c269086620e204bc263133e025c1288d290106299446f9011117e27d475e842b0b6a2f1c5f084470aea397c002814b065e1dfa131cd292199094604b8aeb04a2020c1a3826305ea0bb44c986211a52410a131c86910ea35943ba872d002a20e41988d4a84a3025c0d7c99d05ea21ca0c6c9b31169025e3578d25133e1abc00a826314ca01f403b8341031a025c61a81af14e213d447f864d06ee08147b4904d0106205c532807d00ee063407983c918263e6408482b315e625c4059409794ca01f400a86af06ee267c6948083012e3da41288bb9102e0bc431e8a37165644b2178ca6500fa3302131ca6500fa1abc4cf808319ee0d941bf8e2d1cba00544cf8d2914ca071c33d8ca51cea1924326826315d639e41af8b4305e10dfe0418a6500fa267c1b280150d5e0ddc03b8d290692396c2a8892b038e39d45758b43144201fa1b2c36506ce153c4954377840a3db4154436f8c42420c0c0436991f62e4a082cc77020a3dba1b0c1611f890d4e3c9860720510cf66bd8114862b151c1a9431191921f5c7d988c085e32b4452342278e12077c67082f1044e183c80882f109ea0c4424e870903be338411380810c1e1abc28a89f51ae2253c1ec43118e12077c67082f1044e38ac27a839f091a12c2178c70903be33846aa82f10a2a02040a683cb0622184c2489139177e12d403c869b0b5e09ec72243118e12077c67084f50d5e3554040907d06c220ba113c4f50d5e02041138efe85e313b425942e78b0e442214fc0ad1ba506ee3568af881970e9c4e040b7869e2d647d0840e801316f422585a10011010e021854d088239f40dd83a50196050c05b40cba086384481d40b78086058c0dd80cb0a9a16f42d081e115b202da11bc2e71346249452989b514a1032e1d2808321c2110408780150ff22004700803d02d6032a05bc081083207840218163046e005445d8269033e38ec4ef82af016e2df211bc3230ce638e46a7848112dd06ee0218083046e19cc0dd8415081106ee0dd8015011106ee04181630766010c0f0823721c2161c33981ba846f010c04190e102c60ecc2c3854d206a22ec0f0823706a639143bb8de91d9a127428d8310846f0784021808321c2058c1d985870a9a00546b7882f0377120403f416380861d5a096cf5b00a3058c5534043850e0784021812d00a20e9c0dd8481046e15fc2bd8986846f12042dd8bf500fd06ee02883a70b720d3c2dd88bb11aa199432c81bb1f0a3f3c45b838b1d7d01460968051046e0d3c33288bb010623547668cdb076606ec7c285eb116e179c25a8590846f0d3c33288bb0106235405c80bf148208dc0dd8f85116e179c1bb859080a30a241a781e10b7616e41b5804300a2020c178412d808616e41a780510b76020c0f0812d074e0dac14f8df105e3067c57e8d4910a50a7e7d29072825b128c0dd913880870e243e588d503c20a2409680431a060f82096c34f01060a2462283890f9607840968f85037601041448051105e342c56c41bb8106199432c829e825b16e4295812d227206ea096c52b00a238ec2dd812d0bf10786178801503c2017404441e18ce219dc04082f1010611040f088bb0b7619ac32f805d0b7236c466d829f062a17a47078e2f16a23b3400b801d01d6189c59f828d210a3a24301431583c20bc4041866b0cbe22ec02e8cdb053e3e1400a808109fa16ec2208289188a194c4ca8fd908c23afc2c890cf06a60eca14fcea11f7e0eca0f0c2f1002a19c40f080832096020402e854d1fd60a7c33b88bb09fa35cc81a835304421ddc0098ecd05720c4616d89f4853f153473e905b0106412c110800f167e09b631589f483c3017466d408184da0c4431e8641069e005435780c9053e3d9c288850f03ba0784532854d0bba2cd4040807b0b7a352487485a1014a2b640118b3714d90c4600a8641069e19cc33880c90eae250456c831504d109b62a083890d5e349c1a78b5f1aaa0324188850f074e43842c38ad904d209b419e8d6f1a9d0cf61a78127062b39140cf43118d5e349c178c34f1ece19c4825429f8a9a38c43578e7d0b7a16841f982f11ece14440f0829f0a1e10fc870824b218e33fc255885685e343842c387ab0c3e372467f90c685c744cc3ec88d1083e1f7a16ccaab1cdd0b4606a81011a3209d2159caf304d10a862448db6823310dc77e40e381c60464421429d8e1a27d214cc2e510d50a0e0af84a6850308ac2aa427385fe299a134c84505ea244a113c36120f906c66ff867d19da113a0a1c8bb1a75046609f8143111d044e5468cd71565038e09f81411221013e7d581b50226009402785c9088d013e7b1855b1f9d009610281b1009e0814221869501c6046406080250ad6044c6138a730a21044e2ad86950d3634a43a786f0804b013c08c80b9017e041c071820508861a6c69490cf0b1e40a478f8f4d0f661d3c146822704d200940894269840a099c0758ad321b9099e2388b8c8233038c10284430d2a1a6c6948d1d0c763d32071cd29009e3d8c34c86950232156c22182050a22038c4518267020e))) (q (ReplayFast.packedGroup 6 0x16622080830b6240d43c2851f14ae0ec4346888a801323dc21886a70b6220dc0fc84ff0fc61034474834f0b0a20e43c887c511da238c2e880ef00b223c40af8b8903ce1a343b5876f0eda1d24642878706da03f42eb8daf082e01947128009076e1de4299873107f1016622b805906e63714151440d8fc620dc27f838900da113c0438ab088133334664829087e310f45fb81d919bd0a0e2608689050500fe23d8ac51c1a00fa1f5cfaf10cd0d361a68e2c87cf1bfc5418aa3157905262258148865f0cc41978838879b13d40408928872719547fc41e5891607921bac5370af10cd630e8622831f107c0c742778a420cd2098c13104ed04160828a648377183c0dd404da07e0132012c44500490aae00e82aa81d303a4227427184e237ba0c7c4e30d15005e00b818e868b150c83a43358a560dd2196c5bb1cc90c4635889e0858317bc257429b85ea26c213bc4ad216a01ca132cfd31fd906ce3ff880a834b02bc40180b10fd504e621f8e2a80bb013c224401f9192007c45a82650582017420c843b0de61f5a02ec05d10de23241608d5504d23aa439586e9066607c413284f5003e22d40d986a90e1238ac76787d7019202ac5e881d7034a04e42bb810b019625a473a8b130aea232a132c05d10de230c13b8265118d09de461801f116a06cc02e886f1192355413483330622136427088c511fe16c414d88c104ee110c50942779192007c45a805d10de09a4199829b11823aa439487870e4e1c1c35487d7087609dc6ea824d1a2e2202188c05d10de23246aa82691d521cac199801f116a0c443eb843b01562e02188cd5504d20814188817b1b162312188c05d10de23246aa82691d521cac37481f111860cd4448401f803e4042132ccf3064d06ce0d988c900ba21bc448832f058235541348d4b0e561ba40f888c3011225c46a18b39118a19d401683411a42195c13285ad07264042160c05d10de224419788c9118e358c39587712022007c83d88b480bb217480888c9007609a444883311a9601743eb81f10d52007c45a8d75118202cc4408e5f079102ce21d87290f0e1c94604872b0dae1aa42e28ccd1b96303c397405d8792232401d826920221ab44488331003e22d41e880f3098e220402e88c717720ddc0448971050a09ec14380b280bb10dc697856f0799007e00a8269003e3bcc463805d0c1e2244461833119e1017600f8ef300ba22b482583890f960cec1f5401f80ba22b432682690d5a23243eb83110582020447f86790a7e231426c886f02f61aa400f431184d2183c448808912e23e4c134860f12e20224461805d115a0c8c33a833b062101761a2805c86231f5c134886f019202ac56684e7118e3f0c18842c180ba22b4160833b20950b06883805d115a0054134864d118e0e241f590f90f9613647fb886e80bb005446488c70d4e09a402e860f11220b04461405d918e09a40f9805d1186139c19683eb0646224479486e50e4e358a196c26900ba0e243e5886f065a0ddc08588c30cee406a02ec345118e09a418183890ff60f9c3e5886f065a01743a383890f960d0202ec3890f9621bc46484d900ba2f6c3eb43e7868a0fac0dd88c511220c8c1348345118e0c0c4648d4b06821c94135871b07ce361c45043458d5a02041a283f109ea1fec33c43f181020d1447f88c504d23bcc7ea8891118609a4812871f01120afc5ab43459de61f5c13481790d5a23243078891118602244b8832b167219d47e18511118207743548fb7068a1cac2708723118a1fb469a43eb8d5a2ddc86b43e790de22441928d630e561ba4448803b04d21ec482488c284ef0ccc055827687cb40441e8c9c10f460b9c66d43cd9dbe32cc7f083c882170bc40854363802a19cc0cf8268839f067c0e7826882171d5c0858b9f07121f2a085cbc10a960d3c1668e2b06c5028600a834080b7100422380a11e461434285805b216504160858104879327b44b943bf85ea214a1ddc3531b810eae358909e87271ab432e860d0b9d0e2e3108583193d0836201820c870f1ee41bf8cb287071874821437f8afa27c21bbc9b904d104b609686b686d318846c2436587920e1c1e54327802a09a2178c16313810ace1f88a9a854b151c5ef4273850e0882057c0ad015e20e20d8c1b10cd619c44fa82730b7216ec3004273836227d444f8671206a191482d861f0a9a267c10d800f13822ea20d8c54d002a08dc33b866b0ce206c42dc91050192049c2ef8aeb202222fc7be80af1382267c57b41b1a1623a3411b85bd069e197c33590b9002a19c413984f5059a113c15990fb117e0a946898d9903610ace86785de84e7197c33590b9046e16f400a86710112433c1a78d5f030906c633b866b0cbe19c404481b10731098e2c38180846f197c3358671046e09cc8678fe10c76186c45d86770266005433b8368846f098c00a86770cd619c4159859d07e608dc27a89fd1df6357c4fa808900fe050c3158ff516a108de15985a104c6402433583f30b3a14b4291852904e6005433b8671046e18ac17883551bee355c3fc42f1802a3d643c1842105e2313c785909a8567153413985bc846f050c11b427384c6005433b866b0ce216e42dd86010bbe352400282411c76436a131c66b0ce2098c2dc85bb0c02098c2dc81e10106017466d83b518ba13246b4881d01723ff2131c6712096) (q (ReplayFast.packedGroup 6 0x271c1028a8f190604d42b3409f81aa337a03ec2cb057e2c82039c073047a34a431e40738106299400a809700e601f4086810902222704154809f050e43d4808409f802a0a2c11b819e80e70424088801514ca025c83b823d00ee01f4039828d04ae008c09a85ff093e03aa039c2cf0212044400a8a651176025c83b823d00fa020c70282ed026a31dc04f8f4100e60a5c09882c105420d543578228852f3bfc25184f1052e0d54150c27b194901ce1b38817054214843848e7700e60d52176c2cf1c0a04240888015021a22ec83b823d0bfe127c5a88a3710650b3e04b8a6500ee01f408481111d2e0d3c12d8ee4852f01cc25690e6847b08f430382970cb21ab44cf83351f090a5e532807d010608f43078d7f0212044400a8d29052e19d416786070c1e3e7c56742cf821a2b5c084811120ee11cc4194297821a0424088801520ee299403e8083047a183c6bf81530c1a396c30387d5052e01dc14582cf1202096c74b825d1ede3d4a167c10d047a183472d860702a61f54532807d0106183c6bf81090222251c00d894d07910a5e32d864d0cba078440f828a847b0a5c11e86130c16020c5328109022201dc03e810d012e0b3c0a989f502320b72167c02d128e3dbc480828a852f08f43058109022219cc532807d00ee22ec1a489470c26043404b8fa5178627d211ec09714ca28ac1088da90422054c60c41e18f1a073a02ec40300b906f649a82f305ea217a0dbc1e1089d02f605e883d05da243205ec2f505ca20fa025c04b0062150c8048f1f002a19441a280bd033f067c089cf35037a0be41df40bd8a8600c478f9009068a194454385890ac225640258bcf093a09f428d8c18809700c402585430b1215841e889f4809718cc00a8dc3011100c61d3804b0062161c8708113063a150c13d8219002608f47ed8e4f017a0c0c0db423d81f6150c2bd86330751044e18e85870c660a2c6a685ed1fb60a5c359404b8062161c42c4031862a0e9c1d683a5071208f44fa82cf10ce05fc1e88bb116ba2e8c596803100961be436387371c122ae429e8931206e0d7454083db08e211fc089860915590f461e880151c750f466c780151969033658480cc83b7076c38881c0869b29bc1a643cd913e10dc45243c19e06327a1decf3d027e050448e43b1a012192430243a98c0e32ec64f439d80820aa21c5c01509f90e162a1911286e715842a385888467091c1198547201a33921afc9690c7503ae5a880ea86a70cec56f41ab835620ca1a0c4e9058903be0fe84391dba03bc5f84337802a02247828b2c85f702b4419422988ce1a720e4c2291ab9065e6908d59068105ce2ab85388247193447d40a98392278a047c6490c8e3f2418640698d5a151483340478d520bb403487291f6e057c0fd80d50dda0c1c023406981aa1aa421a8c850e1e1e1c521872f03821d9c1a885b300d1011e17a8353011e1d7c3698046811f1aa43708761008e321436b87290f1e05cc7db404783f603540af82f506a61b040478c0903821d2c10582ed086a1aa417d85c50db2290c6c9872f0152018c0cb80470df21bdc6458253195e147469a86bd0d76048c25241978c321564254417383f603540af82f506a61b040478c0903820bb421a86a90b8a1b643b38351202e1c0437e872119360cdc711819702e50d4e0fd85c50d52035436c84350d9e1c943c48d931f6e1d9c05680e781ce32da1a7c33b19a909961e88f1082ff0d4c2c3867106be0dcc1328e510c1617ac0bf426586e60d7c021834f002a199433986710afe09940648ad9039d0dce021834f1c890d7e021834f0ead0c76021834e85471d0c3d28ed118350a065a8807e84db3d9c2ef4251931e2192109c17b015a06ac2f286e30d0a1d8c26141f99d7a10c446f41e7886a3df20ecc1d9087210ec46e41d98fbe10dc3ee4145858e05120d9cd1f04ae084a021c0430751066e2ae8e1682331a4c67c81b3002a1a6c34b89f5117e219c75e86290c4a0d7c0a5819b15d630cc1918ebd0d2633e446f80151eb204643ba872d1a8106ce349826d19f2005434d89f5117e219c75e835f029606cc0ec8aeb0337066c80841d98c521a4c34b86131f7a182c7c28d9b005a0a041c287f100fa0d9c5d941b393ea1a6c433835f029618a475e88bf0d261a5c3098fbd19f209b400a82370cea124c808819b22722bac12f81b320aa273a0d9cb19072204240888c7702a62cea0cdcf590c2e237a092c125077903be0ec8cce81af15f41c5405984a23f740d94009802a1364004805909d6035c47a898301de192c43381bb07ba1d1a077c0ef0b7616e44338f171b8503be0dd886681af18e402c84eb063a016406b84d909d6138c0cd8e2b0892219c32581bb0e121d1c07781dd0c3a15341e0419b9302218443382ed2092259a06bc6af09c613ac26c81e710c226040f682271c56349c4c68989083210fc3fa815f12f602b406b8fb30336369a0f3c1e7088a144a0f3c64b0d5e143c040843f19ee0c8c0f383cd10cd079e3f980ad12f1016641b82f511c9002626c84e911e61394477864b001224a44334009906e192c47b8431001201641c488670e8e183c077861d073a18f2077d0a915323f2a02cc64b11d2016447884571e5a134c267869b16f2428202cc8e911ee16c40fc815f00b21094476405981060394220827700b23e1422e8df11aa5) (ReplayFast.packedGroup 6 0x71c57c821104f60094591814d0795009606b8043021e071c19d80290d262be403a862b014a3af420c802511be0054089901109d234fc3b4874b0206111c1c48867098e052c039805115da11c400080f304220a1413d8b23076e0d941e58275003a452c4e182db04662db407d80490219043e0818025088e0294808807301ae219c03a8051098e00a400a804300023a3417082df1c76043c19d8f8d05560ab465283931af6132401f410f802a38ec783410380e6029443380750052000422088bf0206046474682ba82070294808844100e6035c433807500a2005402187171da238ec116822b06e608445df820f02060cec636867a82071c5c072804300023e443d284011e8e00fc0878f6f0325029603a9049005101d617589f51f9a010c0128447113e0f240008073014a3dc2014c043005201d40218029002a009415880430052071c00a808901ae0004039886700fe014416f8b510f4a11ac63281210b8d00a6014807f002a02240008b2a80531ab408180291f9a0baa014c1230cc60c8c01284190052427455d41238d5a010c1af41219d1a1c5c1078c6c80bf007c02f8a1c80a3059c02840d78242010c0128419002a05143568a7109b2048c59888a5189a098c0c0802901ad048e1918123212504860b48025028a00547ac860f011210640a188a5025a053c0d781210c422ce42da811b0b7e166a0a1c169028a0054307841902860cbc17a8b311a8a1394424414382d200940a280150c1e0224021800100e6050c48f8839107a16d45aa4143802a183c04486ad083235142748323066623ec09181430cfe36c45578fe104023b04792829282d3051400a860f004a007c419826905ea3e8c6798996829f0cbc5a74145804a005446f901102263af45ff832f02260ccc27c414390d23fdc41e412d877a108a090c0251fc9029620080a480b70e2402d8b18820f2a5c1598a90809301240b88b24809332540248171168a0fd456340fb81f6041c53e8e0d1509041e56083f5151103ee5548aa51c1a2a2a047c0b91d9901be8628e00808708dc07d806f024205fc2a0810700860004251849b187e40d47f58b5f12da023c71f819717e903ee021806f009e04840a1854100e637c407d8ecd175e16e4780857d13e904860378541008601cc2c78ef520d6356c09682ea80df37c4000807300de3f04021885a80df01cc02188bb1ac20484143824b0a9a3114766802500de227c45f822d0396401c2cf859d0b421e947c0835480df010c0128447024201cc62288bb000205140378401163101be125822d041e01bc466414580e6010c45d8d6104960004860412180e6010c0008fc1113e0dbc45f4107820e01cc090814502860e1c0a7824b07060cb411086ad213a413a0a7c107024205141c380730afa15340a2908d0b4205fc0a18043000200941aa8237213a43e470083c905d22b620a2c043009e3b7a090c043000206f442d88f910b9041e03f81070002005411b9018820f010c45d800100e6152454386590cca28ac4fa81d1117e219c68f8a5d163103ae5b1801e814b00043d6406f889a0292014c04f1d8d00064e0800119b60e7c02180cb00e603cc2388bd717b22f5454a8bb11a9214ec121837500de1df40148755165a123c5e585e10bf9030600f805f827a09a2000c3e50d7e2704021838900e603cc66d8471092612343d1823b17a62a545eb8afd165a2f2c1fb80010052048456e86c51d4e2e4c341814480ab053c3fe4025804a01cc6228205088a110c02f816d01963dc402a405f888601cc222805f00aa092c4e08f1480bf111402f858f00e6110c02a80cb01d63dc202fc44513820154222844300e6017c892878a80bf0154222844300e61ac4819810716310156222859700be1114012844300e603040da816904963b8402a88eb117d05a60da820502fe05a42ef8ae082d305a46e041b5840a292c4b18fb9157e2b220b4c621113d030622289c1004a43d202fc025040a01cc68e402580e6110c222805f018200942b781691eca2b244b14169a0661ac4083ccb31eb900965ea80c100be11142218073019603ac7b880730886111402f80c101d6009435889631fc243843dc9117025903ae7f3838512710306433805f80e6017c8a380c100be093a060c44500e6270402f8443049615ac0608df10eee39242908205163203ac1d588be81d734e411c40c188861114039824b0ad6270411280bf9632227a02fc445088601cc4e0805f049615ac58c80bf1592227a05fc24b0ad6073202fc445036a00942228073138202fc05c80c1020e110c3a782e906e20a24075801905b205a46b98c370726080c7f3805f03c60c6418f86911f61080e7dd8c8313d60a8c348831a82d301cc2218445020e270417480c106e203ac1448205073a1d3c0838205088a006401289c11b161c2410981930a5615f45fd816904ce01fa075c0bf017203041028d7b01d641b47b78b3b153a080c7b88926842716243588a7907623f3a101c38f113d03be03680ee83cf0ee4109419f8aba156c85440418082420209ac41f0f4d00365e089c10106378c1f2800d0c7a079c75e400d99b6124c3ab800d04fa09fc246820307460f941a68fa6801b183c73685531c5600343058cbd0406020c1f2813191be3af4089814b04123df2088c3cd114d043617b88d282133b4415d40eb817e)))) (q (q (ReplayFast.packedGroup 6 0x3b1444482e0803b15347c2828704fe18a400e82b90c9a332c15381e305c100763148013003a08641168d84803315340d782b7056a004c00c821b04e609fc1a441af8a9a14b42de85f10bda37042fa874301020a1c4e08dff1276109c5a841a5810203ca0bfc17f0c420eea0bfce170336158417081df040e2b820b1c0890501049e21e838d1f89043e0d28269137e02ac08740f3845e1d5c117800101e639143388df1039a2b641b140f382c600040d780f30b56049a0b1c16301e60b9c0004163845e356a081c79503ae0b12079c001045e040c0db816301e643a4722821481e70054081822f01e6072c56e410397820154000822f1fd60054064810307ae0fb42d08b5f21fa080a081cbc1020608bc00a80c9028e09a456e8cf302fd040e19b8833086210d4081416d82da0bd4114423381722f02117c31d000108ae06a86ea82532f9c094415b81da2f02026c04d02b500060008e8e80ab000402a408f8002023a039c00100e506de00081b6845300043e84131800204c2109c00109ad06e600081b8840f000413641a58002069202cc00100b1081600088d6840700047b341f98002102a0f0c0011309076600082e2839b00044a041cb800208ba078c00101e1071e0008e82838b000476541bd800228220dac001098906ce00082c881ff000407f41af800233b20a3c001028d049e0008126832f00046e840e9800203a2019c0010065064e000835a831b00041664181800240f20bfc001104905c6000910a82db00044034169800241fa0b3c0011ef905960008dfc82b700047bd415980023b220a7c0011c31031600080c481930004064414d8002081a0a4c0010fb5051600087de82870004407412f80022022096c0011025048e00087ce824300043f7411f80021fda08dc0010fa504660008804822f0004415411580021fa2088c0011031043e000882882170004406410580022052081c001106103ae000880a81cb00043f240b180021f72043c0010fc1020e00087cc80ef000441a404f80021122014c00108950096000881080470524000c029004a021c000804f0842039475b80b1004600a47ac8025010e01dc1a38431085a16d43548083126d02c601480250046021c058842b05362372043c087004600a40754087809e021c00080770eae3c42034c2f52295008e01180690792404404380290c42098c30681050782040a082c621010e01dc02780010d421ddc08a4069879200a4082810b0c42410c04385830afa327c1e08739046e01a2085c029004a237c75e8437117d04162108024810f438403bc0870712270403b4103804a03b64a982f50eb503ae0fc8024810f03ac0148025010e237c75e84312021021e027800104ca1ab4014802500020bac4be8621010e039413b80ed1dce18ea075c029004a063405882f5141e165a063c0eb1065021e027800105ba0b840b3812f067902165d980c680a7040c0278037010a014c043824913822eca081c153009e00dc37a88bf06d2227a07bcb2b17aa2cb45ae8b8b01ee2f62006c5ff001903ee39a87151c39031e0718b2c8173000422740b1917a0bd45084097850a008c06480231cae0a141648df10eae0714240809701320f644f98832812f0a1406380238002013c08b82850eae03ec72b80230732025a011c001009e02c408b8285007a395c01280fb0eee3a9c3cc82e9014206042918225045619347358b1d004602641e99010816300040279090812f013c000863d076a2912041c333016209e203bc04f00023b52027c001001a299404180771db634a40278391113e1ebc45f40778106025c05c8105207e00940a98d7b1b1e227c1e4842d114d013e0a98a6500ee000476d80250106415c02789f481f700042a38777103903ce00081b881bf219c1758cb31fc1035e5159070817f02b409a40b783e20ca41a140a581aa1a3c5c3871305a6333201ac6590cca05fc7508fcf0069023e5d987e680eb02b4089406f95fa21da02ac41900aa01bc166407383b21c72037c41900aa152c18e8b5919b6107408585bd1b2202dc3a283a122123d9c1f04055810238ac6af4051856e4434778404f82223da4188404b82b2056c35e4049841e084411281b28087120c5504029800228f2012cbc100030004014886680030094303860d000232ec01480d7008601cc1758049005a3c0c02884551d720faa024c2eb0d363ccc2b28fda800300a4000862105d5000606b803b004a183c044860d0d5a00a4021800102361a7422a86490c9a196c02490311fae18fa024ce071c0a0782014c02500520124356863f06fe161c0274049805200942a88049011e012c78986148097012406b80730052012c02a820f004a154412584410c163cac1bc873f00de037c05c833b1f1a3daa024c07300960154220804880ab00c4012404b81ae0094025802901ae01cc01280430002092c2a8820f00aa023c03a902d0ad6101c1be837b1d0a046c34e866709aa12d42a885eb1bba14c408f81e0811f035c039816480eb035c03984b7011e1eca02acd57039900a6012800100e61a4c34b896b005227d431580551ffe22fc855824a80ab00940188441005227d431580730093000440040298d26035c039869712d600942f380010c1a183c31089750c66187c12580551aae02fa012c0d7008600540148075014a219c081810f0d26) (q (ReplayFast.packedGroup 6 0x32ec686867509b202dc00a88511076211c4268d8908be0ee4420874d1c8607943b2824d0266332c0ba84bf08a61ae4425406b8c0e18340228cbb1a1a16fc26c80150c5a1d6c035884f10a220ec42381fd0a061a9c04f8c87202a03541ff8b6b004e1e6c29a8a5680d70cc400ec6070c1a011465d8d0d0b7e136405b80150c5a007441e8123113621e444981ef01aa10a401588990d4e390404f8c871a12295c1ff85351ccd00ae09184ef003e225c05f8d1908bd0076303860d008a32ec686867509b2005401580e5123e242448a81f50852007448e84ef04d2246c6c483b9121e0b4472181b500da093448886810265007600a80e50f6e1ed432d8675016e066c00e402b802a183c04486070c1a011465d8d0d0b7e19c426c80b70bf604fc0f6802b020a042c08c80dd00d6254c09685030d4e1da4282874b06ae0ff41db80eb00522cf2035c10b09de03ac4d2856d004900ae0f680b7027e181c30680451976343426c802b09de026c06a806b144a28540bd8171015a1b9c0d3406b8c1a181c0228d0d197602dc09f84ef013601ac06a869b0cb619d426c85fb085202ac50d80bd1242290c05d86cd140d02f60bd81ed027e1b4c36787610eba1d2c3b186c1090a39ec141815708a20db425c8a188157063c05f86cf0da230243728cab034e09340ba8179063e27fa035ca29143e063c51d402b83da181c30680451976343426c8953005628fc4ed850301aa1dbc64280ff02021aac0cc816f0d6900ae3068607008a343405b80150c1e32ec2df86750bf618b4035823b12a607b409f84d9017a1a9c0d185d907e2040c28280ef015602b40158517073502f60f6813f09b2289c4ec8f8b15e224bc05e86cf0eb21e246c981011486121c7ce8199126205bc07d84bc817b30243a5875f0ec632ac73d824d06da35cc2f98133147231041418a3480d718343038d0d12a602dc65d85bf09b217ec3168c4903da04fc28186a703460fc43b481030a0a03bc032806b181202b44a58173199902ee4ad8957031e255204dc9d713a6063c4e840458cb61ab433a80450c1a3f840af80cf002a02f4199809a808b033c32d86ad1fc202dc00a8045125e02f40b68f49087a053409f819e808b196c356869d019e00543068f171fc219c433a80bb11f6097c15788fb0d3a187c3028fe1017a037c0b680ad0496083c02280c50f422bdc49340bb855e01847a480bd02da10d48818c850e52408405d40cf8c1a196c3568fe10cea005419783250662057c1728922816f183c05b80cf0d5a3f8443840cf8c1e033c07a82f5029103d630780f509b21834303800f016e1ab433f8323066e32ec44180d5022220cc21a829e822318343038d0d001e02dc35680f509b219fc191860f066e005449e81931f660fdc41940f5822a03d430786070c1a32ec19b88831a1a00540f88d4b0e561c943748c0902c2045c08e824d011205a459c81a919de00b40ba8fd10221058608a80f50c1e181c30683371a961cac68680cf05f62e0417a8204822b03d430786070c1a0cdc6868015022a24f40c981fb0d520d0c7d9872b0e4634d41f1883281eb183c067801501ea0bd442440f58662033e05b860f0c0e183400a86ad122e050c067832306660ca44cd89fb02be34340078a23066e19fc26c80f519ee20cc5169051017d057e7f0869d1316097478b40f5945e1f243e381431a1a32ec4a98883066e058469f40cf8c1e005448b80cf145e0cdc5ff8832819f183c00a8917019e28b42778833066e352c39586d7112a050c21a80ad220607840368fc31415033e3078015122e05ec25d8143066e352c39586e90356183c00a847c816f183c00a864d0c96033c48b814313f60cdc35480b70e561ba423e832902f206aa067c0f50e361c94326860f002a071c19b80cf1a8103d600a860f0c96193432e8643019e022459c80f5057a0c2a07ac8af027a24b2067c325066224b200ec0151356011c07a801d04d1011e192833105ea210200ecd650ed230244d580150c5a007407a819f019e246405e820112123d240238caa81eb00544d5801d1232033c07a819e829b139c06789ab0d56040c05682ae81eb139c355815f027e2fdc08180f5033231ea067c0e519a204ba00ec9ab002a07fc356861f003a1a742df8f49182215bc7cf401d9aca1dbc64289ab002a13fc3618927003a03940a6883d017a290c38b816b019e0c5a00ec6ab19a204bc00e888c833f20f444684e71c0502de48b80b713f502fe0f780be83370e5c1b0417f841a1d42022c0451c95058e8588bf281032c2c6c68c1480cf0b5416b81da803b04fc0774019887a074c809400f81e6007400c8dc11272186c30e8f85034a270404080671a52434c1108afd001e0aec4474019834a019c18a8d290032402c0cd82dd13823dc452240818032020400e8287048102060338541003a006486982c301e6067c0408e17014219dc2d18fb903ba0c82033c1a5003a18f475a801d0c7a014c0338fc1117d019e00e801900aa0bc480f8be4806b18f46a48964803b00747228df1003219cc3ab8671002a15244d38e311c9a073c03388fb15dd00762dc8549006a0dac07980190ce2199428881df226100660798081003205fc5648d551c7600742f685f7138234b40b1401d8d5e0204029801902fe153400e90e1044206c400780130a220ae40ef87a907e6) (ReplayFast.packedGroup 6 0x16a4076826f0516347c4d14077961206447a98bc10e66051a02acdf5013203341d7402f9c5a19d4338801d00ee28ac27d802f00aa0a2a017c01d00ee28ac27d8493092e11c429185931c5a016c01e86750ce203240458839028e2c2c60a819d005e0fd4067408b8cea19c40d6407780b601dc309838a80ef016c01e865b0cce0e2c30580772271016e33a8671003a13d42778e2d00b628ac1e780110aa206fa03bcfbf01390196716815480b713bc7168d550cea19c406480558132016a01ec03d00ca00a201ec015007a015461486750ce2100403b855d01260a2c0488757087e023a01ec03d0115024633a867105161d5c048409380aa199c33a8e2d09e202f2048c0b91cba0eca03bc551002a199c02a8fd30cea19c400e853119ba0f1402d80c9030d016e02d828a80ab100c02a8c0c80cb199c33a84f50a1a3e5405e405589de00a2011c02300ee015480e806480ef032c5e083ef00ee2b72032c07700ca2b7203bc0070ead0156006806f17822f5402a8bd70baa18f46a48077012206cc07c409195fa2382037ccdb05e22f5c31e8d4900de2b741f2806507ca18f4037800d092a2bf4043801520d2214a037c00d0366001c037826b037101961fb8bd280bf2abc14c405780ae0004825805f002a032456e810f21a6352202fc05701e60054064812b08e21d5c5eb8bd900fa005c02f83031e0d015e00a86af09ea003c538404b80a2436c04b80170046012c5ec85b105962c948a48ac300ae2c7a02fc2cb164a2b0c37d8b1e80af24c439a871507ea14ec617405180fa2f62025cbd900fa012c1c48d2921b6005c1918547001e2cac76a8afd1ee2157c15280570b1a1ee486780511a5a08c419b888302921a7c0598fb680a33f2402885af08022aaa025c38900a63f02011c00f17ad005e13d8064800f0a24142803d002e008c00384f5050a00f40118dd704fa00540b28349029e035c0b2814f03663fbc42c85210a4a08d415c894905860944472812112ba2554104894a800f375c0034023802a008c0a780d680470844142806b002a005c13e803d051206cc045814f02ca0d24025802312561abc03c84f5055e182c3248bbf07b2146471584c912fe04a411689f480470a24142803d002e084400a808b018a024c011805f178203b4077841280bf00f400a808b04d20314049802901de065c3d64023814e06cc1448285007a09f400b8211002a022c0a780c5012a05941a4804b17ae01ac135805f163e2c9c06f832b072a32bc5928703004632441fd80910c220f7c5e08b2f01d2124c7c340df802a001449786a301be27e450189cd041204ba06fc181060e0c143ca8b2109b21b6c54f405f80be068409e832b116222cc08d8c8710f9017e0358005002a24bc0d082ff113621e464381228097005459c8b67171e082c1a580df01ea09a400f805f027a287c07589d10302012a07acb8f17ae0f545f68bc101d2008c077cf1b1a19037e5eb806b09ea2e541ef901081af005c13e803d20de373c7c340cf8a7a1cf43b9408d99020b6a00bc285019e01ac00a808d0aa200f430a8bfb0bd6005c27e80d6802f005400b80c481af035c0d980de811b023406bc03d0512005406b408d8366023406fccdb042902360678df5050a037c04680ef1f821abc05e8edf117d03be067828500d62a1a046c285019e00f40468dd70d5e02f412381830b0e1a6c2f68e1e811b0a140678df501be0ed4286850b087e154401e8dd7017a200476f808d13ea05ac7a140df8aa2054c53282490d5e02f476f89f514562fec0b140cf802a033a06ec0d50031033e14480cf007a035e39d808b0f5a20ca067ccdb03662caa05ec06b01ad02ee19f806a81432cac419409b864601aa042c01d010901a6034810d229501d603a8166811702640624065861e0282031cb15161e2b9c58181251621012e2e280d503fa3bf40938397222a405400c87690eea018c0328c09195633342cc808b009605f404d86c8809705743608e2300961be204dc0d502f205dc2044085834a026a039c01d0c7901b63fd892880bb19340c4405b807a0312021c04307120074356800f0f7219e402d84f500e608ca02dc01d0d5a18ec30d86210c7a003c3dc8679219e408c1c480150112010c00f8ce7085e21c400e86ad16a21b2c8298ddb226e062c63780b880870e2400a806b003a1ab403680bb00b6003c04b87b90c7a18ec33c8d290c42010c27a88a4808702246738b0500860bea02dc00f00da0e2400a81f700d60c8c00e86ad04d210bc06780b9012e016c53880af09ea03f464287290179016e1c480b9002a09a4007801d0d5a016c044821309ea25a41f380cb0c6d016e035833b001e00741c480b9002a09a4356805d01ba39d4186896909ea016c40b8ee90109016e1c4902f00b628da06ec01d11fe09a40fb806b0646032c6948a371dfe010c37f83b7017a24b440d893e80bb02e4035801d16ea187c0658d29146e041c02e866e819f0054134842f178102f66a08336817710e4748806a816f06ec41940ab803a026e35686791e323cc2035c01d001e1ee4849401d8c1e336c30780150112007410a80b6808b007405b860f002a022410a860f1bc1007600e86751725007600a860f0112007402280b702822cb2022c01d002a01141988082808b0074303860d008a343403584ef003e076419886070c1a))) (q (q (ReplayFast.packedGroup 6 0x654007801715da000c4bb80a910aa07545e081c51961000e17780130c5a07cc010800f09ce141c3ba872d032a000c0168d63064600ac0ca8130805b059c010801314b20c8c194804900ba27a2001caed1e1e004c0f98021001e139c283876f190a005c08f8ec3134602fc0018e5f133100ae15780eb0f821f0c0cd89d08007004c273847100421a9c0078209015a351c01587bb0f7a040c06880d3000604ec038838906b202e4040402183020082015c0ad0681008644d80130d5604140fe82ff000a14243ba872d0d56041404d8fb68027004c000812d03f628fc354802b06861cac50e800f01e6008419f891d1942136405588de80570c8c010c06b11bd006e35b801b084e4012009c0171339003e0c0800d805e00e42868ed900721abc006802d001e007433a865b006600ac59c400f806e00b40108039001a00bc065800f00261abc5a8863b016a00c401c800f09de004c6aa80c9029e14fc14e8468806f00840168039001a00bc065800f09de143400986af1aaa1a5c34d80e116a244dc7779059127210140a78031958a4042010c01300fe21c400e8020805b00dc016801300fe37043108870805b00340178031005900de016802f001a032c01b803116a100de009802f001a032c595801d1bd500b66aa8013005e00e428684ef0d5e00b463281f901c61c5c0b4804313e900b60098d5501c605a4017800d0196010c0168a8705fe2d4446c400d80e64044017803900e6136420c8d55001a00140b381131d7a1aa419891551f6d00360068037007201cc009805b0daa22fc03f8b411d7900de01c80730026355401e8f05005a038c2ba807f00ea0d6460e8d8d16250036017803909de13640098d55087e01cc006816700560ddc59c802d006e044c0f380688057355401580050662044a015cd5502ce00bc21f803909de00ac808811300d2063c01bc2f705fe225a015cd55002600bc21f80391e0a0bf41308037022601a417b82ff066600ac434805d02950036017803900e610fc277850d09b2004c20c86af1aaa0c8c33a800d008a059c023833b007e00143528fb70e563284089404782ce0c8c0ac8aeb015e2c1458b88db0d0e234a01fc67500e6003c0238cdb037a019401f404781e20142022c073202100e601c80130d5e01ac00790628083001c1454039801e004c53a8d55012e3cdc0638b2c805b25140024013805e10646aa84f500820074309801302721c2400781eb03be40444fa816710ce01d403480390cba00b47c7831305be0874112869b02960a5436781348073010400e886713ea1c240ef800f0c2613d403c8d9b0d422efa009c04109ea004c022800f06a63ddc357851103be00e43058613005e013c686801d1aaa27d403a88bf00fa1c5c18982df1aae0ec46cd8b19009a2bfa01cc041003a4042009c0450082184c305801d09ea11c40178d550a322e6401c800f00260d4c15c9011117e003c5de80cb009e0fec023840100ea018a023c0751ee90116020801d002e2baa020c00f1aaa13d40178041087e158a020c4f50d5e19e43238af9005e013c1138381019601ba01bc1131e1e011c020402f9c5635540448fe9005e00da020c329111900be0118d55001e00bc02083e8805f00bc7158d5501120282017cfe9001e0074017804515e64042022cd550083001c064403b801a014a01bc03d165900d62e280d500ce0292006c057007618b40208007006a15440068037034a01842f68dd9005a01ec30a828b13ea3af40b3823f00923ddc0a584d909ea027c46f403b8082001c01a8037034a015c6ec807b008a00144fa802d00760a2c11f804717250116022803480af00d401b8dd7006a1544122824900ee015c03e807313e901f600d91211f1e13d451540779d7a006c4534057802a00d4030801d02ce237c0898d472021010672e8035808200d410b8d48806b00d402082170c7a015c00240358082085c0068077165643a42138ed3006901de02082170c7a005c4e2405b8c622d4a020c05b008200345328fcd0309016e0a98041084e00dc5328c791f9a02344fa4041801a00dc030805b00ee34a431e8a6500f601f4731804104b6095c3d2849b09b213dc75e88df02ce027c0a5407d80fa016a03bc05b00ee01f613d8d29006901de02d800d006e04dc532807b0422240477b405b80ee00340038037034a016c24f874314ca054c1088ed114c607a202dc05b00ee003401b8e630672070c416407780b6069403b8d290c7a001c006803702a634dc10889f503d21c5c16e8d8f011a4484349869b196a0f1c0e1821e80ef054c0068d2901ed016e00381a50515016601183e480ab3cdc00f403d89ea031a00bc017002a09ac02c801504d6032456e4017801e005c00a826b007a015c7828bd70b6a030201ec017002a09ac3ab8e49007a19d43398ad7018100f61358e49003a005c00a82c702ce2b540894017802a09ac00b80891c8a015a00bc00f04d6005c7248ac30eae2c9400e801517ae0fd400f82f9021d005e5ec90db00fa025c0078017229100ce2a18fbc805f015400a802f1bea00cc02d803d076a06345e0402f803a19c433a86670cb600f402d802f09e2022c51584cd0aa202f430a85ed00ed022e1e1815a80ab00bc278801d14562fec3338675099a016c01e865b0ce2150c6948de9150e038488e81d10bda015403b83c30146) (ReplayFast.packedGroup 5 0x30c014400592920064433809b04a200140068863087a2cc4004801e8027052c0358013001a221400cc2f50005004e191801314b2000c17a80048027000c17a8886802334a42c38581193a15ec2c38581034a004c7f7800f0006086402580110c6a2bf400f90ff02fe4402009c00f0c66012c001400f93821e8c2c380232021002e4fa9011009204c2002c145001a02c400f8431002a020c002809b1a89001604382f700070034001800b0286003c00980f3002a0394002806b03760c8c6548024800b002c00282ff0245002e00a801b000a0bfc00f80130042003c00c800b003a03740fe83f72229007648484e913a1002e01080190026006c00282ff003a002c6438878803b0064010800f002635e40fe8017006a2422005c01b000a0064010800f002e004c056800b13a1006e00e801b0042004c079806b017606ec1918a9f1af1002e0fe82fd194600ac6bc87690ede1dc419482ef18121e1c005401d800600744a18004803b006c0018021002601ac05d8323122e00746bc40278076092a00cc01909b2006c00780f3004e2f0400a8a9f0052192c0e48d1704b2258400282ff00aa001c00d40278032136400980f310ce00b401384df0376010c0368a0c804f219c00c84d90036010c013402d8032006c001801d0176245a00ec003002603cc27484df016e28b200cc019002600846bc832300d6219a00cc0190092006a00cc0190026008465187750e5a0054486801b01e635e48108323005a27a200cc013004235e417783230031006e00e84d9002e13e487080f3003500760108017023e13e40198012803700740a84003802e000c08f801b0042004c01783231af100be00b80031e12006603580048007005400d80130042006400180e5121235e4191806b000a2bb417788e50092243200dc01309ca000c19340198026006c27280030042003c00c802e804f02ec0428910803303540ff85c51aca049c68d911500321da40138535181209c4655402f802a039200dc0210b8a000c238800f002e004c07981ff1662141c1918769181200bc01a80e5003600c4147401b864608740b3816d000e006a01ac5070ed230243b887750b8a176478e86a7190e027c5b58cab199a039c183830904561bbc01a816f0c5e0c0438c8e22805f004c010800f03fe141c3b48c09002e047c01788548007000c002801309ce008403586ad003a0c8c31d8d790c4205b2019c09b1af100c6126804080171a9c2e28351222a15cc31786ef0b2a16dc3c08499191a00c4129800b01b239540e0403185220a3c06d8222805f171404f9015181e3332016c255008100ae2b885c10345000e009862d09ce)) (q (ReplayFast.packedGroup 2 0x1884746803b048e0422003c001002e01cc575400580be00060068001000a0044003800d002a002a003c01110cd00160398013000a087418e803b000e3af42e28167199a1c44391805907660ed41b684191afa01a421f80092021004e002800310ce004c6394005804e0012004c0092201004e11280128013) (ReplayFast.packedGroup 1 0x1800121c1000e0008017000e000c2c38aea800700040018007001e005c575886d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22968 : (runProg 6 (evenMask 217) (s22968,get4 s22968 0) p22968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h44 h76 h82 h88 h90 h96 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4796 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R Z5528 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,(R (R Z7724 u44 44) u108 108),Z2004,Z2004⟩,Z2989⟩,⟨⟨Z183,(R (R Z4957 u76 76) u102 102),Z183,Z183⟩,⟨Z1110,(R (R Z6726 u44 44) u108 108),Z1110,Z1110⟩,Z2155,(R u126 Z3228 126)⟩,⟨⟨(R Z378 u24 24),Z5080,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u28 Z1418 28),Z7009,(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R (R Z2475 u44 44) u47 47),Z3522⟩,⟨⟨(R u79 Z645 79),Z5293,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z7450,Z1813,Z1813⟩,Z2687,Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4868 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5557 u90 90) u102 102),Z940,Z940⟩,⟨Z2035,(R (R Z7762 u44 44) u108 108),Z2035,Z2035⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4982 u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z6843 u44 44) u108 108),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2187,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z415 1),(R Z5113 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1499 u95 95),(R (R Z7082 u24 24) u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2525 113),Z3602⟩,⟨⟨Z690,Z5345,Z690,Z690⟩,⟨Z1847,(R (R Z7524 u24 24) u88 88),Z1847,Z1847⟩,(R u113 Z2732 113),Z3875⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4909 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,(R Z5582 u90 90),Z980,Z980⟩,⟨Z2063,Z7813,Z2063,Z2063⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨Z287,(R (R Z5021 u76 76) u102 102),Z287,Z287⟩,⟨Z1294,Z6883,Z1294,Z1294⟩,(R Z2318 u47 47),Z3327⟩,⟨⟨Z475,Z5174,Z475,Z475⟩,⟨(R (R Z1547 u90 90) u96 96),Z7134,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u113 Z2568 113),Z3651⟩,⟨⟨Z715,Z5393,Z715,Z715⟩,⟨Z1911,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z1911,Z1911⟩,(R u63 Z2811 63),(R (R Z4385 u90 90) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4932 u76 76),Z141,Z141⟩,⟨Z1063,(R Z5789 u102 102),Z1063,Z1063⟩,⟨Z2121,Z7852,Z2121,Z2121⟩,(R u126 Z3212 126)⟩,⟨⟨(R u79 Z331 79),(R (R Z5054 u76 76) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z6956 u24 24) u88 88),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,Z2355,Z3434⟩,⟨⟨(R u15 Z524 15),(R Z5233 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1752,(R (R Z7319 u24 24) u88 88),Z1752,Z1752⟩,(R u113 Z2624 113),Z3719⟩,⟨⟨(R u79 Z744 79),Z5441,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1933,(R (R Z7564 u24 24) u88 88),Z1933,Z1933⟩,(R u49 Z2920 49),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4814 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5543 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,Z7741,Z2010,Z2010⟩,Z2994⟩,⟨⟨(R Z193 u76 76),(R Z4964 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u82 Z1121 82),Z6730,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z2167,(R u63 Z3237 63)⟩,⟨⟨Z386,(R Z5088 u90 90),Z386,Z386⟩,⟨Z1456,Z7015,Z1456,Z1456⟩,(R (R Z2479 u44 44) u47 47),Z3531⟩,⟨⟨(R u79 Z656 79),Z5298,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,(R (R Z7494 u24 24) u88 88),Z1818,Z1818⟩,(R Z2694 u120 120),Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4874 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,(R (R Z5563 u90 90) u120 120),Z950,Z950⟩,⟨Z2040,Z7767,Z2040,Z2040⟩,(R u127 Z3062 127)⟩,⟨⟨Z260,(R Z4989 u76 76),Z260,Z260⟩,⟨Z1260,Z6847,Z1260,Z1260⟩,(R (R Z2214 u44 44) u47 47),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z437 65),(R Z5129 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1503 32),(R (R Z7088 u24 24) u88 88),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2530 113),Z3617⟩,⟨⟨Z694,Z5356,Z694,Z694⟩,⟨Z1857,(R (R Z7529 u24 24) u88 88),Z1857,Z1857⟩,(R u113 Z2743 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4914 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1012 82),Z5625,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z7823 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u28 Z1301 28),Z6893,(R u28 Z1301 28),(R u28 Z1301 28)⟩,Z2328,Z3372⟩,⟨⟨Z492,(R Z5199 u102 102),Z492,Z492⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7147 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2572 113),Z3672⟩,⟨⟨Z719,Z5413,Z719,Z719⟩,⟨(R Z1918 u102 102),(R (R Z7551 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2846 127),(R Z4395 u90 90)⟩⟩,⟨⟨⟨Z154,(R (R Z4938 u76 76) u90 90),Z154,Z154⟩,⟨(R Z1075 u81 81),(R Z5797 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2131,(R u126 Z3216 126)⟩,⟨⟨(R u79 Z341 79),Z5063,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 Z1398 28),Z6982,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2363,Z3456⟩,⟨⟨(R u79 Z556 79),Z5245,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1762,(R (R Z7401 u24 24) u88 88),Z1762,Z1762⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5509 u90 90),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1937,(R (R Z7626 u44 44) u108 108),Z1937,Z1937⟩,(R u113 Z2943 113),Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4821 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z903 82),(R (R Z5548 u90 90) u120 120),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z2025 u111 111),Z7746,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3005⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6796 u24 24) u88 88),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,Z2172,(R u127 Z3248 127)⟩,⟨⟨Z397,(R Z5105 u90 90),Z397,Z397⟩,⟨Z1479,(R (R Z7027 u44 44) u108 108),Z1479,Z1479⟩,(R (R Z2503 u108 108) u111 111),Z3542⟩,⟨⟨(R u79 Z660 79),Z5319,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1824,(R (R Z7515 u24 24) u88 88),Z1824,Z1824⟩,(R Z2699 u120 120),Z3832⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R (R Z5569 u90 90) u120 120),Z962,Z962⟩,⟨Z2044,(R (R Z7788 u44 44) u108 108),Z2044,Z2044⟩,(R u28 Z3086 28)⟩,⟨⟨Z267,(R Z4998 u76 76),Z267,Z267⟩,⟨Z1280,(R (R Z6864 u44 44) u108 108),Z1280,Z1280⟩,(R (R Z2236 u108 108) u111 111),(R u127 Z3296 127)⟩,⟨⟨(R u65 Z447 65),(R Z5135 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1512 32),(R (R Z7092 u24 24) u88 88),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u113 (R Z2540 u81 81) 113),Z3632⟩,⟨⟨Z706,Z5378,Z706,Z706⟩,⟨Z1867,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z1867,Z1867⟩,Z2753,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4918 u76 76) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1046,Z5648,Z1046,Z1046⟩,⟨Z2083,(R (R Z7833 u44 44) u108 108),Z2083,Z2083⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z302 15),(R (R Z5033 u76 76) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u28 Z1343 28),(R (R Z6932 u24 24) u88 88),(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R Z2343 u111 111),Z3393⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5223 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7158 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 (R u82 Z2576 82) 113),Z3686⟩,⟨⟨Z723,(R (R Z5422 u90 90) u102 102),Z723,Z723⟩,⟨Z1923,(R (R Z7556 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z2852 127),(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z4945 u76 76),Z165,Z165⟩,⟨Z1086,(R Z5812 u102 102),Z1086,Z1086⟩,Z2136,(R u126 Z3220 126)⟩,⟨⟨Z349,Z5067,Z349,Z349⟩,⟨(R u28 Z1404 28),Z6990,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u126 Z2380 126),Z3467⟩,⟨⟨(R u28 Z579 28),(R Z5280 u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1788,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z1788,Z1788⟩,Z2652,Z3762⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5517 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1941,Z7695,Z1941,Z1941⟩,(R u113 Z2953 113),(R Z4775 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5553 u90 90) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2030,(R (R Z7754 u44 44) u108 108),Z2030,Z2030⟩,(R u63 Z3035 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z4975 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R (R Z6803 u24 24) u88 88),Z1171,Z1171⟩,Z2182,(R u127 Z3254 127)⟩,⟨⟨(R Z403 u88 88),(R Z5109 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1494 u95 95),Z7032,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2515 49),Z3581⟩,⟨⟨Z679,(R Z5332 u90 90),Z679,Z679⟩,⟨Z1831,(R (R Z7520 u24 24) u88 88),Z1831,Z1831⟩,(R u49 Z2707 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4905 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z969 u81 81),(R Z5577 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,(R (R Z7803 u44 44) u108 108),Z2048,Z2048⟩,(R Z3119 u92 92)⟩,⟨⟨Z276,(R Z5014 u76 76),Z276,Z276⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6876 u44 44) u108 108),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R Z2241 u111 111),Z3320⟩,⟨⟨Z459,(R Z5158 u102 102),Z459,Z459⟩,⟨Z1534,(R (R Z7123 u44 44) u108 108),Z1534,Z1534⟩,(R u49 Z2544 49),Z3641⟩,⟨⟨Z711,(R Z5384 u102 102),Z711,Z711⟩,⟨Z1873,(R (R Z7542 u24 24) u88 88),Z1873,Z1873⟩,(R u126 Z2788 126),(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4924 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1053,(R Z5754 u102 102),Z1053,Z1053⟩,⟨Z2112,(R (R Z7843 u44 44) u108 108),Z2112,Z2112⟩,(R u126 Z3208 126)⟩,⟨⟨(R u15 Z314 15),(R Z5040 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1382,(R (R Z6951 u24 24) u88 88),Z1382,Z1382⟩,Z2348,Z3399⟩,⟨⟨(R u15 Z513 15),(R Z5228 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1723,(R (R Z7310 u24 24) u88 88),Z1723,Z1723⟩,(R u49 Z2610 49),Z3707⟩,⟨⟨(R u15 Z735 15),(R Z5427 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1929,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z1929,Z1929⟩,(R Z2883 u24 24),(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z4952 u76 76) u90 90),Z174,Z174⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5835 u120 120),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,Z2145,(R u126 Z3224 126)⟩,⟨⟨Z366,(R Z5074 u90 90),Z366,Z366⟩,⟨(R u28 Z1410 28),Z6997,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u126 Z2390 126),Z3505⟩,⟨⟨(R u15 Z621 15),Z5285,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,(R (R Z7410 u24 24) u88 88),Z1800,Z1800⟩,Z2671,Z3793⟩,⟨⟨(R u15 Z765 15),(R (R Z5523 u90 90) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1947,(R (R Z7713 u44 44) u108 108),Z1947,Z1947⟩,Z2961,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R (R Z5529 u90 90) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2006,(R (R Z7725 u44 44) u108 108),Z2006,Z2006⟩,(R Z2990 u62 62)⟩,⟨⟨Z186,(R Z4959 u76 76),Z186,Z186⟩,⟨Z1112,Z6727,Z1112,Z1112⟩,Z2156,(R u126 Z3229 126)⟩,⟨⟨(R Z379 u24 24),Z5081,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1447,(R (R Z7011 u44 44) u108 108),Z1447,Z1447⟩,(R (R Z2476 u44 44) u47 47),Z3524⟩,⟨⟨(R u79 Z646 79),Z5294,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,Z7472,Z1814,Z1814⟩,Z2688,Z3813⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4869 u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R Z5559 u90 90),Z941,Z941⟩,⟨Z2036,Z7763,Z2036,Z2036⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z239 65),(R Z4984 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),Z6844,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2188 u108 108),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z424 1),Z5115,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,(R (R Z7084 u24 24) u88 88),Z1500,Z1500⟩,(R u113 Z2526 113),Z3613⟩,⟨⟨Z691,Z5350,Z691,Z691⟩,⟨Z1848,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z1848,Z1848⟩,(R u113 Z2733 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4911 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z990 28),(R (R Z5584 u90 90) u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2065,Z7815,Z2065,Z2065⟩,Z3124⟩,⟨⟨Z290,(R (R Z5022 u76 76) u102 102),Z290,Z290⟩,⟨Z1295,(R (R Z6887 u24 24) u88 88),Z1295,Z1295⟩,(R Z2319 u47 47),Z3352⟩,⟨⟨Z478,(R Z5175 u120 120),Z478,Z478⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z7135,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R u113 Z2569 113),Z3661⟩,⟨⟨Z716,(R Z5394 u120 120),Z716,Z716⟩,⟨Z1912,(R (R Z7548 u24 24) u88 88),Z1912,Z1912⟩,(R u63 Z2814 63),(R (R Z4387 u90 90) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4933 u76 76),Z146,Z146⟩,⟨(R Z1071 u81 81),(R Z5792 u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2125,(R u126 Z3213 126)⟩,⟨⟨(R u79 Z334 79),Z5058,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1393 u95 95),(R (R Z6957 u24 24) u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2357,Z3451⟩,⟨⟨(R u79 Z550 79),Z5237,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1759 u102 102),(R (R Z7348 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2632 113),Z3733⟩,⟨⟨(R u79 Z747 79),(R Z5476 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,(R (R Z7566 u24 24) u88 88),Z1934,Z1934⟩,(R u49 Z2921 49),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4817 u90 90) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2013,(R (R Z7743 u44 44) u108 108),Z2013,Z2013⟩,(R u126 Z2997 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4966 u76 76) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),Z6738,(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2168,(R u63 Z3238 63)⟩,⟨⟨Z390,Z5094,Z390,Z390⟩,⟨(R Z1470 u31 31),(R (R Z7017 u44 44) u108 108),(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2494,Z3536⟩,⟨⟨(R u79 Z657 79),Z5303,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1819,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z1819,Z1819⟩,(R Z2695 u120 120),Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z951,(R Z5564 u90 90),Z951,Z951⟩,⟨Z2041,Z7768,Z2041,Z2041⟩,(R u127 Z3063 127)⟩,⟨⟨Z261,(R Z4992 u76 76),Z261,Z261⟩,⟨Z1273,(R (R Z6851 u44 44) u108 108),Z1273,Z1273⟩,Z2229,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z440 65),Z5130,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1506,(R (R Z7089 u24 24) u88 88),Z1506,Z1506⟩,(R u113 Z2531 113),Z3618⟩,⟨⟨Z695,Z5359,Z695,Z695⟩,⟨Z1860,(R (R Z7530 u24 24) u88 88),Z1860,Z1860⟩,(R u113 Z2744 113),(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4915 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5634,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7824 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R Z298 u102 102),(R (R Z5027 u76 76) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u28 Z1304 28),(R (R Z6896 u44 44) u108 108),(R u28 Z1304 28),(R u28 Z1304 28)⟩,Z2329,Z3378⟩,⟨⟨Z503,(R Z5208 u90 90),Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2573 113),Z3680⟩,⟨⟨Z720,(R Z5418 u90 90),Z720,Z720⟩,⟨(R Z1919 u102 102),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2847 127),(R Z4416 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4939 u76 76),Z158,Z158⟩,⟨Z1076,(R Z5798 u102 102),Z1076,Z1076⟩,Z2133,(R u126 Z3217 126)⟩,⟨⟨(R u79 Z343 79),(R Z5064 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6984,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2366,Z3460⟩,⟨⟨(R u79 Z557 79),(R Z5249 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1763 u102 102),(R (R Z7402 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨Z758,(R Z5511 u90 90),Z758,Z758⟩,⟨Z1938,Z7689,Z1938,Z1938⟩,(R u113 Z2946 113),Z4766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4822 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5549 u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R Z2027 u111 111),Z7747,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u126 Z3008 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z4971 u76 76) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z6799 u24 24) u88 88),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2179,(R u127 Z3249 127)⟩,⟨⟨(R Z400 u88 88),(R (R Z5106 u90 90) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1481,(R (R Z7028 u44 44) u108 108),Z1481,Z1481⟩,(R Z2504 u111 111),Z3543⟩,⟨⟨Z669,(R Z5327 u90 90),Z669,Z669⟩,⟨Z1825,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z1825,Z1825⟩,Z2700,Z3842⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4898 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z965 u81 81),(R Z5570 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2045,(R (R Z7790 u44 44) u108 108),Z2045,Z2045⟩,Z3099⟩,⟨⟨Z270,(R (R Z4999 u76 76) u120 120),Z270,Z270⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6869 u44 44) u108 108),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2237 u108 108) u111 111),Z3317⟩,⟨⟨(R u65 Z449 65),(R Z5148 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1514 32),(R (R Z7093 u24 24) u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2541,Z3633⟩,⟨⟨Z707,(R Z5379 u120 120),Z707,Z707⟩,⟨(R Z1868 u108 108),(R (R Z7536 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2765,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4919 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,(R Z5650 u120 120),Z1048,Z1048⟩,⟨Z2084,(R (R Z7834 u44 44) u108 108),Z2084,Z2084⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z305 15),(R Z5034 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1349 28),Z6939,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2344 u111 111),Z3394⟩,⟨⟨(R Z510 u90 90),(R Z5225 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7164 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 (R u82 Z2577 82) 113),Z3688⟩,⟨⟨(R u15 Z726 15),(R Z5423 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1925,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z1925,Z1925⟩,(R Z2855 u120 120),(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z166,(R Z4948 u76 76),Z166,Z166⟩,⟨Z1096,(R (R Z5814 u102 102) u120 120),Z1096,Z1096⟩,Z2141,(R u126 Z3221 126)⟩,⟨⟨Z353,Z5068,Z353,Z353⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6993,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u126 Z2384 126),Z3498⟩,⟨⟨(R Z587 u44 44),(R Z5281 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1796,(R (R Z7407 u24 24) u88 88),Z1796,Z1796⟩,Z2658,Z3763⟩,⟨⟨(R u15 Z762 15),(R (R Z5518 u90 90) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1942,(R (R Z7700 u44 44) u108 108),Z1942,Z1942⟩,(R u113 Z2955 113),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4859 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5554 u90 90) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2032,(R (R Z7759 u44 44) u108 108),Z2032,Z2032⟩,(R u127 Z3045 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z6804 u24 24) u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R Z2183 u108 108),(R u127 Z3257 127)⟩,⟨⟨(R Z404 u88 88),(R Z5110 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1495 u95 95),Z7034,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2517 49),Z3589⟩,⟨⟨Z681,(R Z5333 u90 90),Z681,Z681⟩,⟨Z1834,(R (R Z7521 u24 24) u88 88),Z1834,Z1834⟩,(R u49 Z2719 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4906 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R Z5578 u90 90) u120 120),Z970,Z970⟩,⟨Z2049,(R (R Z7808 u44 44) u108 108),Z2049,Z2049⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z281,(R Z5017 u76 76),Z281,Z281⟩,⟨(R u28 Z1289 28),(R (R Z6877 u44 44) u108 108),(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2295,Z3322⟩,⟨⟨Z466,(R Z5161 u102 102),Z466,Z466⟩,⟨(R u126 Z1535 126),Z7129,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u49 Z2546 49),Z3642⟩,⟨⟨Z712,(R Z5386 u102 102),Z712,Z712⟩,⟨Z1880,(R (R Z7543 u24 24) u88 88),Z1880,Z1880⟩,(R u126 Z2797 126),(R Z4313 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4927 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1057,(R Z5757 u102 102),Z1057,Z1057⟩,⟨Z2113,(R (R Z7844 u44 44) u108 108),Z2113,Z2113⟩,(R u126 Z3209 126)⟩,⟨⟨(R u15 Z317 15),(R Z5049 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z6952 u24 24) u88 88),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,Z2349,Z3417⟩,⟨⟨(R u15 Z517 15),(R Z5230 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1735,(R (R Z7313 u24 24) u88 88),Z1735,Z1735⟩,(R u113 Z2621 113),Z3708⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5428 u90 90) u120 120),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1930,(R (R Z7561 u24 24) u88 88),Z1930,Z1930⟩,(R Z2884 u24 24),(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z177,(R Z4953 u76 76),Z177,Z177⟩,⟨(R u82 Z1107 82),(R Z5869 u120 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z2146,(R u126 Z3225 126)⟩,⟨⟨Z375,Z5076,Z375,Z375⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6999,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u126 Z2393 126),Z3517⟩,⟨⟨(R u15 Z622 15),Z5287,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,Z7437,Z1808,Z1808⟩,Z2681,Z3794⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5525 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1977,Z7716,Z1977,Z1977⟩,Z2965,(R Z4790 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4799 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z5530 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2007,(R (R Z7726 u44 44) u108 108),Z2007,Z2007⟩,(R Z2991 u62 62)⟩,⟨⟨(R Z189 u76 76),(R Z4962 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u82 Z1119 82),Z6728,(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R Z2159 u44 44),(R u63 Z3232 63)⟩,⟨⟨Z380,Z5084,Z380,Z380⟩,⟨Z1452,Z7012,Z1452,Z1452⟩,(R (R Z2477 u44 44) u47 47),Z3527⟩,⟨⟨(R u79 Z647 79),(R Z5295 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,(R (R Z7490 u24 24) u88 88),Z1815,Z1815⟩,Z2689,Z3817⟩⟩,⟨⟨⟨Z35,(R Z4872 u102 102),Z35,Z35⟩,⟨Z948,(R Z5561 u90 90),Z948,Z948⟩,⟨Z2038,Z7764,Z2038,Z2038⟩,(R u127 Z3057 127)⟩,⟨⟨Z244,(R Z4987 u76 76),Z244,Z244⟩,⟨Z1236,Z6845,Z1236,Z1236⟩,(R (R Z2211 u44 44) u47 47),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u1 Z426 1),Z5125,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1501 32),(R (R Z7085 u24 24) u88 88),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u113 Z2527 113),Z3614⟩,⟨⟨Z692,(R Z5354 u102 102),Z692,Z692⟩,⟨Z1850,(R (R Z7527 u24 24) u88 88),Z1850,Z1850⟩,(R u113 Z2738 113),Z3881⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4912 u76 76) u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z999 82),Z5615,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2074,Z7817,Z2074,Z2074⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5024 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1298,Z6891,Z1298,Z1298⟩,Z2326,Z3355⟩,⟨⟨Z483,Z5176,Z483,Z483⟩,⟨Z1659,Z7143,Z1659,Z1659⟩,(R u113 Z2570 113),Z3665⟩,⟨⟨Z717,Z5401,Z717,Z717⟩,⟨Z1913,(R (R Z7549 u24 24) u88 88),Z1913,Z1913⟩,(R u63 Z2815 63),(R (R Z4388 u90 90) u102 102)⟩⟩,⟨⟨⟨Z152,(R (R Z4934 u76 76) u120 120),Z152,Z152⟩,⟨(R Z1072 u81 81),(R (R Z5793 u102 102) u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2128,(R u126 Z3214 126)⟩,⟨⟨(R u79 Z335 79),(R Z5059 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z6958 u24 24) u88 88),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2359,Z3452⟩,⟨⟨(R u79 Z551 79),(R Z5238 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1760 u102 102),(R (R Z7398 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2633 113),Z3735⟩,⟨⟨(R u79 Z748 79),(R Z5477 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1935,Z7581,Z1935,Z1935⟩,(R u49 Z2932 49),(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4818 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5546 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z7744,Z2015,Z2015⟩,(R u126 Z3002 126)⟩,⟨⟨(R u1 Z201 1),(R (R Z4967 u76 76) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z6743 u44 44) u108 108),Z1129,Z1129⟩,Z2170,(R u63 Z3241 63)⟩,⟨⟨Z392,(R Z5102 u90 90),Z392,Z392⟩,⟨(R Z1471 u31 31),Z7020,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2495,Z3538⟩,⟨⟨(R u79 Z658 79),(R Z5304 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1821,(R (R Z7512 u24 24) u88 88),Z1821,Z1821⟩,(R Z2696 u120 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R Z5567 u90 90),Z952,Z952⟩,⟨Z2042,(R (R Z7777 u44 44) u108 108),Z2042,Z2042⟩,Z3071⟩,⟨⟨Z262,(R (R Z4993 u76 76) u102 102),Z262,Z262⟩,⟨Z1274,(R (R Z6858 u44 44) u108 108),Z1274,Z1274⟩,Z2230,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u65 Z441 65),Z5131,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1508,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z1508,Z1508⟩,(R u113 Z2534 113),Z3619⟩,⟨⟨Z702,(R Z5360 u120 120),Z702,Z702⟩,⟨Z1863,(R (R Z7532 u24 24) u88 88),Z1863,Z1863⟩,(R u113 Z2745 113),(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4916 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R Z5635 u120 120),Z1023,Z1023⟩,⟨(R Z2081 u120 120),(R (R Z7825 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R Z299 u102 102),(R Z5029 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1307,Z6897,Z1307,Z1307⟩,Z2330,Z3380⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5213 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7153 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 (R u82 Z2574 82) 113),Z3682⟩,⟨⟨Z721,(R Z5419 u90 90),Z721,Z721⟩,⟨(R Z1920 u102 102),(R (R Z7553 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z2849 127),(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4942 u76 76),Z159,Z159⟩,⟨Z1084,(R Z5800 u102 102),Z1084,Z1084⟩,Z2134,(R u126 Z3218 126)⟩,⟨⟨(R u79 Z344 79),Z5065,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6985,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2375,Z3464⟩,⟨⟨(R Z562 u76 76),(R Z5277 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1765,(R (R Z7403 u24 24) u88 88),Z1765,Z1765⟩,Z2645,Z3760⟩,⟨⟨(R u15 Z759 15),(R (R Z5512 u90 90) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1939,(R (R Z7692 u44 44) u108 108),Z1939,Z1939⟩,(R u113 Z2947 113),Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4823 u90 90) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5551 u90 90) u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R Z2028 u111 111),(R (R Z7749 u44 44) u108 108),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3015 u90 90)⟩,⟨⟨(R u65 Z225 65),(R (R Z4972 u76 76) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1155 u31 31),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2180,(R u127 Z3250 127)⟩,⟨⟨Z401,(R Z5107 u90 90),Z401,Z401⟩,⟨Z1482,(R (R Z7029 u44 44) u108 108),Z1482,Z1482⟩,(R (R Z2505 u108 108) u111 111),Z3553⟩,⟨⟨Z671,(R Z5328 u90 90),Z671,Z671⟩,⟨Z1828,(R (R Z7518 u24 24) u88 88),Z1828,Z1828⟩,(R u49 Z2705 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4901 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u81 81),(R Z5573 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2046,(R (R Z7798 u44 44) u108 108),Z2046,Z2046⟩,Z3108⟩,⟨⟨Z272,(R (R Z5012 u76 76) u102 102),Z272,Z272⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6874 u44 44) u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R (R Z2238 u108 108) u111 111),Z3318⟩,⟨⟨(R u65 Z450 65),Z5150,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1517,(R (R Z7094 u24 24) u88 88),Z1517,Z1517⟩,(R u49 Z2542 49),Z3635⟩,⟨⟨Z708,(R Z5382 u102 102),Z708,Z708⟩,⟨(R Z1870 u108 108),(R (R Z7539 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2769,(R Z4133 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4921 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1051,(R Z5673 u102 102),Z1051,Z1051⟩,⟨Z2108,(R (R Z7835 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z308 15),(R Z5038 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1350 28),(R (R Z6948 u24 24) u88 88),(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R Z2345 u111 111),Z3395⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5226 u90 90) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7165 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2597 49),Z3697⟩,⟨⟨(R u15 Z728 15),(R Z5424 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1927,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z1927,Z1927⟩,Z2871,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z167,(R (R Z4949 u76 76) u120 120),Z167,Z167⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5832 u120 120),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,Z2142,(R u126 Z3222 126)⟩,⟨⟨Z354,Z5069,Z354,Z354⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6994,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u126 Z2386 126),Z3500⟩,⟨⟨Z618,(R (R Z5282 u102 102) u120 120),Z618,Z618⟩,⟨Z1797,(R (R Z7408 u24 24) u88 88),Z1797,Z1797⟩,Z2664,Z3764⟩,⟨⟨(R u15 Z763 15),(R Z5519 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,(R (R Z7707 u44 44) u108 108),Z1943,Z1943⟩,(R u113 Z2956 113),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5555 u90 90) u102 102),Z917,Z917⟩,⟨Z2033,(R (R Z7760 u44 44) u108 108),Z2033,Z2033⟩,(R u127 Z3049 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4977 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6834 u44 44) u108 108),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R Z2184 u108 108),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z405 u88 88),(R Z5111 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1496 u95 95),Z7036,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2519 49),Z3591⟩,⟨⟨Z688,(R Z5336 u90 90),Z688,Z688⟩,⟨Z1837,(R (R Z7522 u24 24) u88 88),Z1837,Z1837⟩,(R u113 Z2727 113),Z3866⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4907 u76 76) u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u28 Z978 28),(R Z5579 u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2050,(R (R Z7809 u44 44) u108 108),Z2050,Z2050⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨Z284,(R (R Z5018 u76 76) u120 120),Z284,Z284⟩,⟨(R u28 Z1291 28),Z6879,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2300,Z3325⟩,⟨⟨Z471,Z5165,Z471,Z471⟩,⟨(R u126 Z1536 126),Z7130,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u49 Z2547 49),Z3644⟩,⟨⟨Z713,(R (R Z5387 u102 102) u120 120),Z713,Z713⟩,⟨Z1892,(R (R Z7544 u24 24) u88 88),Z1892,Z1892⟩,(R (R Z2802 u102 102) u120 120),(R Z4315 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4928 u76 76) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1058,(R (R Z5758 u102 102) u120 120),Z1058,Z1058⟩,⟨Z2115,(R (R Z7845 u44 44) u108 108),Z2115,Z2115⟩,(R u126 Z3210 126)⟩,⟨⟨(R u15 Z320 15),(R (R Z5051 u76 76) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,Z2350,Z3418⟩,⟨⟨(R u15 Z518 15),(R Z5231 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1736,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z1736,Z1736⟩,(R u113 Z2622 113),Z3710⟩,⟨⟨(R u79 Z742 79),(R Z5429 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,(R (R Z7562 u24 24) u88 88),Z1931,Z1931⟩,(R Z2885 u24 24),(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z179,(R Z4954 u76 76),Z179,Z179⟩,⟨(R u82 Z1108 82),Z6713,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2153,(R u126 Z3226 126)⟩,⟨⟨(R Z376 u24 24),Z5078,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7000,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R Z2396 u102 102),Z3519⟩,⟨⟨(R u15 Z630 15),Z5288,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1809,(R (R Z7439 u44 44) u108 108),Z1809,Z1809⟩,Z2682,Z3797⟩,⟨⟨(R u15 Z767 15),(R Z5526 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u47 47),Z7717,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2986 u62 62),Z4792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4813 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5542 u90 90) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2009,(R (R Z7736 u44 44) u108 108),Z2009,Z2009⟩,(R u126 Z2992 126)⟩,⟨⟨(R Z192 u76 76),(R (R Z4963 u76 76) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u82 Z1120 82),Z6729,(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R Z2162 u44 44),(R u63 Z3234 63)⟩,⟨⟨Z383,(R Z5085 u120 120),Z383,Z383⟩,⟨Z1455,Z7014,Z1455,Z1455⟩,(R Z2478 u47 47),Z3528⟩,⟨⟨(R u79 Z648 79),Z5296,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R (R Z7491 u24 24) u88 88),Z1817,Z1817⟩,Z2693,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4873 u102 102) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,(R Z5562 u90 90),Z949,Z949⟩,⟨Z2039,Z7766,Z2039,Z2039⟩,(R u127 Z3061 127)⟩,⟨⟨Z247,(R (R Z4988 u76 76) u120 120),Z247,Z247⟩,⟨Z1259,Z6846,Z1259,Z1259⟩,(R (R Z2212 u44 44) u47 47),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z434 65),Z5128,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1502 32),(R (R Z7087 u24 24) u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2528 113),Z3615⟩,⟨⟨Z693,Z5355,Z693,Z693⟩,⟨Z1856,(R (R Z7528 u24 24) u88 88),Z1856,Z1856⟩,(R u113 Z2739 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4913 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1000 82),(R Z5623 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z7818 u44 44) u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z5025 u76 76) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u28 Z1300 28),Z6892,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2327,Z3357⟩,⟨⟨Z484,(R Z5194 u90 90),Z484,Z484⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7145,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 (R u82 Z2571 82) 113),Z3668⟩,⟨⟨Z718,(R Z5412 u120 120),Z718,Z718⟩,⟨Z1917,(R (R Z7550 u24 24) u88 88),Z1917,Z1917⟩,(R u63 Z2826 63),(R Z4393 u90 90)⟩⟩,⟨⟨⟨Z153,(R Z4935 u76 76),Z153,Z153⟩,⟨(R Z1074 u81 81),(R Z5794 u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2130,(R u126 Z3215 126)⟩,⟨⟨(R u79 Z340 79),Z5061,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1397 28),(R (R Z6966 u44 44) u108 108),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2361,Z3455⟩,⟨⟨(R u79 Z555 79),Z5242,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1761 u102 102),(R (R Z7400 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2634 113),Z3756⟩,⟨⟨(R u79 Z751 79),Z5484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1936,Z7617,Z1936,Z1936⟩,(R u113 Z2940 113),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4819 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z902 82),(R Z5547 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z2024 u111 111),Z7745,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u126 Z3003 126)⟩,⟨⟨(R u1 Z211 1),(R (R Z4969 u76 76) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1151 u24 24) u31 31),Z6746,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,Z2171,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z394,(R Z5103 u90 90),Z394,Z394⟩,⟨Z1478,(R (R Z7022 u44 44) u108 108),Z1478,Z1478⟩,(R (R Z2501 u108 108) u111 111),Z3540⟩,⟨⟨(R u79 Z659 79),(R Z5307 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1822,(R (R Z7514 u24 24) u88 88),Z1822,Z1822⟩,(R Z2698 u120 120),Z3831⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4880 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z5568 u90 90),Z960,Z960⟩,⟨Z2043,(R (R Z7782 u44 44) u108 108),Z2043,Z2043⟩,(R u28 Z3080 28)⟩,⟨⟨Z263,(R Z4995 u76 76),Z263,Z263⟩,⟨Z1277,Z6861,Z1277,Z1277⟩,Z2231,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z446 65),Z5134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1511 32),(R (R Z7091 u24 24) u88 88),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u113 Z2537 113),Z3620⟩,⟨⟨Z705,(R Z5373 u102 102),Z705,Z705⟩,⟨(R Z1866 u108 108),(R (R Z7533 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2750,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4917 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5636,Z1025,Z1025⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7826 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,(R u127 Z3162 127)⟩,⟨⟨Z300,(R Z5032 u76 76),Z300,Z300⟩,⟨Z1341,Z6899,Z1341,Z1341⟩,(R Z2342 u111 111),Z3392⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5222 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2575 113),Z3684⟩,⟨⟨Z722,(R Z5421 u90 90),Z722,Z722⟩,⟨(R Z1922 u102 102),(R (R Z7554 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z2850 127),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4943 u76 76) u102 102),Z164,Z164⟩,⟨Z1085,(R (R Z5811 u102 102) u120 120),Z1085,Z1085⟩,Z2135,(R u126 Z3219 126)⟩,⟨⟨(R u79 Z346 79),Z5066,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z6987 u44 44) u108 108),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2377 126),Z3465⟩,⟨⟨(R u28 Z573 28),(R Z5278 u102 102),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1770,(R (R Z7404 u24 24) u88 88),Z1770,Z1770⟩,Z2647,Z3761⟩,⟨⟨(R u15 Z760 15),(R Z5514 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1940,Z7694,Z1940,Z1940⟩,(R u113 Z2952 113),(R Z4770 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4824 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5552 u90 90) u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R Z2029 u111 111),Z7752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z4974 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z6802 u24 24) u88 88),Z1168,Z1168⟩,Z2181,(R u127 Z3253 127)⟩,⟨⟨(R Z402 u88 88),(R Z5108 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1492,(R (R Z7030 u44 44) u108 108),Z1492,Z1492⟩,(R u49 Z2514 49),Z3557⟩,⟨⟨Z677,(R (R Z5331 u90 90) u102 102),Z677,Z677⟩,⟨Z1830,(R (R Z7519 u24 24) u88 88),Z1830,Z1830⟩,(R u49 Z2706 49),Z3848⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4904 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z967 u81 81),(R Z5575 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2047,Z7801,Z2047,Z2047⟩,(R Z3118 u108 108)⟩,⟨⟨Z275,(R Z5013 u76 76),Z275,Z275⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6875 u44 44) u108 108),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R (R Z2240 u108 108) u111 111),Z3319⟩,⟨⟨(R u65 Z452 65),Z5153,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1525 u62 62),(R (R Z7102 u44 44) u108 108),(R Z1525 u62 62),(R Z1525 u62 62)⟩,(R u49 Z2543 49),Z3639⟩,⟨⟨Z709,(R Z5383 u102 102),Z709,Z709⟩,⟨Z1871,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z1871,Z1871⟩,(R Z2778 u62 62),(R Z4135 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4923 u76 76) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1052,(R Z5676 u102 102),Z1052,Z1052⟩,⟨Z2110,(R (R Z7836 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5039 u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1351 28),(R (R Z6949 u24 24) u88 88),(R u28 Z1351 28),(R u28 Z1351 28)⟩,(R Z2347 u111 111),Z3397⟩,⟨⟨Z512,(R Z5227 u90 90),Z512,Z512⟩,⟨Z1712,(R (R Z7166 u44 44) u108 108),Z1712,Z1712⟩,(R u49 Z2598 49),Z3701⟩,⟨⟨(R u15 Z732 15),(R Z5426 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1928,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z1928,Z1928⟩,(R Z2882 u24 24),(R (R Z4742 u76 76) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z4950 u76 76),Z173,Z173⟩,⟨(R Z1100 u24 24),Z5833,(R Z1100 u24 24),(R Z1100 u24 24)⟩,Z2144,(R u126 Z3223 126)⟩,⟨⟨Z360,(R Z5070 u120 120),Z360,Z360⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z6996 u44 44) u108 108),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2387,Z3501⟩,⟨⟨(R u15 Z619 15),(R Z5283 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1799,(R (R Z7409 u24 24) u88 88),Z1799,Z1799⟩,Z2666,Z3769⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5522 u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1944,Z7710,Z1944,Z1944⟩,(R u113 Z2958 113),(R Z4785 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4865 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R (R Z5556 u90 90) u102 102) u120 120),Z938,Z938⟩,⟨Z2034,(R (R Z7761 u44 44) u108 108),Z2034,Z2034⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z237 65),(R Z4981 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z6840,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R Z2186 u108 108),Z3264⟩,⟨⟨(R u1 Z414 1),(R (R Z5112 u90 90) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u95 95),(R (R Z7068 u24 24) u88 88),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2524 49),Z3595⟩,⟨⟨Z689,(R Z5338 u90 90),Z689,Z689⟩,⟨Z1845,(R (R Z7523 u24 24) u88 88),Z1845,Z1845⟩,(R u113 Z2731 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4908 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),(R (R Z5581 u90 90) u120 120),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2061,(R (R Z7810 u44 44) u108 108),Z2061,Z2061⟩,(R (R Z3122 u92 92) u108 108)⟩,⟨⟨Z285,(R Z5019 u76 76),Z285,Z285⟩,⟨(R u28 Z1292 28),Z6881,(R u28 Z1292 28),(R u28 Z1292 28)⟩,(R Z2317 u47 47),Z3326⟩,⟨⟨Z472,Z5173,Z472,Z472⟩,⟨(R u126 Z1546 126),(R (R Z7132 u44 44) u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u49 Z2549 49),Z3649⟩,⟨⟨Z714,(R Z5388 u102 102),Z714,Z714⟩,⟨Z1894,(R (R Z7545 u24 24) u88 88),Z1894,Z1894⟩,Z2806,(R Z4384 u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4930 u76 76),Z139,Z139⟩,⟨Z1059,(R Z5783 u120 120),Z1059,Z1059⟩,⟨Z2116,(R (R Z7847 u44 44) u108 108),Z2116,Z2116⟩,(R u126 Z3211 126)⟩,⟨⟨(R u79 Z328 79),(R Z5052 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z6955 u24 24) u88 88),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,Z2352,Z3420⟩,⟨⟨(R u15 Z519 15),(R (R Z5232 u90 90) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1737,(R (R Z7317 u24 24) u88 88),Z1737,Z1737⟩,(R u113 Z2623 113),Z3716⟩,⟨⟨(R u79 Z743 79),(R Z5434 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1932,(R (R Z7563 u24 24) u88 88),Z1932,Z1932⟩,Z2912,(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨Z180,(R Z4956 u76 76),Z180,Z180⟩,⟨(R u82 Z1109 82),Z6721,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2154,(R u126 Z3227 126)⟩,⟨⟨(R Z377 u24 24),(R Z5079 u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z7004 u44 44) u108 108),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2454,Z3521⟩,⟨⟨(R u15 Z634 15),(R Z5289 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z7445,Z1812,Z1812⟩,Z2683,Z3799⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5527 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2002 u47 47),(R (R Z7718 u44 44) u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z2987 u62 62),Z4795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22968 ok22968)
