import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s37968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 738667310071709708) (lf 57349)) (node (lf 121506840682637) (lf 981877088682983464) (lf 8707854102468317904964) (lf 121506840682637)) (node (lf 1581247) (lf 9150539907251877609496) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 9298276037806919712880) (lf 7047258149) (lf 7047258149))) (node (node (lf 79790579942186610048679940) (lf 3309881) (lf 8707854071681992327180) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 954868685058244672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439435) (lf 864783491727196200) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 909832138022010900) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3195235) (lf 8707745998485074772004) (lf 11745239183)) (node (lf 59926403964965) (lf 6862891436130552741904) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361361107) (lf 927843783054671916) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 14966898758) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 981891930814890000) (lf 111063828348996) (lf 1237015)) (node (lf 100617327796375) (lf 7084306412609045069848) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 7600923351756606799930) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553852) (lf 1062958376529264710) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1335435) (lf 3178773) (lf 7453250294686092181516) (lf 1335435)) (node (lf 10551816850932691550222) (lf 117658683621420) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1597507) (lf 7822176177757792567324) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 891817738707189768) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 3195205) (lf 7231925398996240449556) (lf 11342520453)) (node (lf 127005875314855) (lf 117660831105100) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458688525) (lf 7600878305864728363048) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091627) (lf 122606552809508) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10035389081661512712200) (lf 3408241) (lf 127554489745446) (lf 10035389081661512712200)) (node (lf 11142328850567594819598) (lf 927820693310373904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820741) (lf 1080977167783411756) (lf 6241820741) (lf 6241820741)) (node (lf 2072805) (lf 882810542271004722) (lf 2072805) (lf 2072805))) (node (node (lf 31337759285257) (lf 878301993096364056) (lf 15570108496) (lf 31337759285257)) (node (lf 66524816023593) (lf 963853888912719896) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369933) (lf 1135012667535753280) (lf 8389369933) (lf 8389369933)) (node (lf 1056891) (lf 5460866824533992112136) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 8707664920497642422284) (lf 9463472261)) (node (lf 1318945) (lf 963877534318641198) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 7084369465202851627036) (lf 14295801989) (lf 14295801989)) (node (lf 13282196226605860044900) (lf 860280996711710732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476885643) (lf 3342667) (lf 8707908119275567382548) (lf 11476885643)) (node (lf 57728185999397) (lf 981901280086278228) (lf 57728185999397) (lf 57728185999397)) (node (lf 12322920481182758551622) (lf 927833887450169384) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943823) (lf 14966636582) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3383707) (lf 129753781469226) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 9298023783451228373008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5839151175) (lf 7600923345159537033262) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 122609103093816) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107127827) (lf 1135014318682636312) (lf 107757508788280) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 7600878297068635340824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297895580) (lf 1117005965339246668) (lf 138553297895580) (lf 138553297895580)) (node (lf 1958111) (lf 93467615510536) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 882782498147827724) (lf 9597689991)) (node (lf 12953329809) (lf 1135007172595253302) (lf 12953329809) (lf 12953329809)) (node (lf 15637979273) (lf 963856087936237596) (lf 15637979273) (lf 15637979273)) (node (lf 15638241449) (lf 990896930777956364) (lf 15638241449) (lf 15638241449))) (node (node (lf 702640716170477700) (lf 3211609) (lf 120957285662756) (lf 702640716170477700)) (node (lf 32438613270539) (lf 1135039058432458864) (lf 32438613270539) (lf 32438613270539)) (node (lf 7583965261) (lf 9150548923247225389096) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837160) (lf 1004410480452206634) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268876947) (lf 783715955024183312) (lf 13288128568) (lf 10268876947)) (node (lf 12684927125) (lf 9298239956233342550032) (lf 12684927125) (lf 12684927125)) (node (lf 991319) (lf 837769591349788726) (lf 991319) (lf 991319)) (node (lf 8255332411) (lf 891820491177246788) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569877) (lf 1080953531236483100) (lf 7748542341442337062972) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 8855301930079440338968) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1876163) (lf 8855392031758801862734) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 7453367386077380771848) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 8707601870102859120652) (lf 155659)) (node (lf 121508719730837) (lf 1134999476013858856) (lf 1062960569982255178) (lf 121508719730837)) (node (lf 1581121) (lf 9150548914451132366872) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1004384089891045384) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740061028098951421958) (lf 3506491) (lf 7305649324896429572116) (lf 9740061028098951421958)) (node (lf 15369314469) (lf 981890282822516800) (lf 15369314469) (lf 15369314469)) (node (lf 981897982089117834) (lf 963862685005742120) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 990896931314827284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3211625) (lf 1062939679261327396) (lf 11745222791)) (node (lf 33538124849165) (lf 9297861653864642740240) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056162730178) (lf 105558217064492) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712098005) (lf 1564752) (lf 16712098005) (lf 16712098005))) (node (node (lf 10268893331) (lf 1116999919636250640) (lf 127556503011396) (lf 10268893331)) (node (lf 855784546461073558) (lf 7895963151853741735960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956382669815962) (lf 954865381221695546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498287898684) (lf 1004423676739420234) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 8707628891700623392780) (lf 7158066364012550996100)) (node (lf 1564833) (lf 136350381572140) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 864776894657429532) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 105012487913480) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342651529) (lf 3342661) (lf 990873288056438804) (lf 11342651529)) (node (lf 8486322024707362447522) (lf 136352529055820) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388872717) (lf 9297978760649094119464) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 1004411579561197604) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 720655664502898824) (lf 3539313) (lf 882796791798988838) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 783705505100316688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 1117009263874179116) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 909832140035276850) (lf 2023543) (lf 2023543))) (node (node (lf 3825410057) (lf 89620398833688) (lf 129757136912476) (lf 3825410057)) (node (lf 11511308769138242289688) (lf 1134990677302935576) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 51132995575837) (lf 7896161332227578953792) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105595) (lf 630578718380752904) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 76971183112204) (lf 10000375941)) (node (lf 270365) (lf 1116999921649516590) (lf 270365) (lf 270365)) (node (lf 12027736550504854511682) (lf 837755297698627612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 860285394758287372) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1155085) (lf 3359055) (lf 765702100364902436) (lf 1155085)) (node (lf 92919941079177) (lf 1135023667417153620) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717255) (lf 1080956277062467624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1004413778718703654) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 89619861889040) (lf 1062942977796014122) (lf 14161240211)) (node (lf 12550824083) (lf 1080943082922934288) (lf 12550824083) (lf 12550824083)) (node (lf 65426781003847) (lf 954858784151928878) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 120959097602104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 783715955829489692) (lf 990902974870536248) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 9150404799263056248856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761937) (lf 1080980466318344268) (lf 761937) (lf 761937)) (node (lf 8658067577) (lf 103363220307976) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 7453376395475658784780) (lf 11208351879)) (node (lf 319523) (lf 927843788759089210) (lf 319523) (lf 319523)) (node (lf 127556637982856) (lf 1134992876326453276) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016041) (lf 1004392886789505044) (lf 16712016041) (lf 16712016041))) (node (node (lf 85771370446980) (lf 3490139) (lf 7453286336677250744356) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 5756068777307456864272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716465226540220432) (lf 9150666016837537234984) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541480) (lf 1004418177033715754) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295408787) (lf 878304191582781456) (lf 14764703800) (lf 14295408787)) (node (lf 103366039732372) (lf 6715317487938654404632) (lf 103366039732372) (lf 103366039732372)) (node (lf 696345) (lf 7600923349557583544374) (lf 696345) (lf 696345)) (node (lf 16980599003) (lf 945863686705791044) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 8117513251714218213436) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 954846689524023320) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 9150548944137946316878) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281792) (lf 81373255860236) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 7231871351402665394188) (lf 1204357)) (node (lf 8117414157133615939732) (lf 105564055535660) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241696) (lf 9150666008041444212760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 860280996443275272) (lf 1941733) (lf 1941733))) (node (node (lf 9731907719) (lf 3375425) (lf 97866467393556) (lf 9731907719)) (node (lf 30239321546759) (lf 1116998271643877440) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921925) (lf 1134999473395957800) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930661) (lf 1062972117538930708) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 3342697) (lf 8707628905994274553894) (lf 1187857)) (node (lf 11068316684945203691532) (lf 756683907336044560) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8929206034056095482002) (lf 1135012667535654956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990869) (lf 14765514844) (lf 1990869) (lf 1990869))) (node (node (lf 12282159251) (lf 878287699444989976) (lf 127556637229126) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9297915701458217795608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 9150512904345811009594) (lf 8389369947) (lf 8389369947)) (node (lf 17249050861) (lf 122610311200848) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 107761535320076) (lf 2483101701)) (node (lf 1564827) (lf 819750800632234030) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 963856087935975452) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 990896930509520904) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3260743) (lf 7748479269057321205780) (lf 5033271307)) (node (lf 1384489) (lf 963883583041880142) (lf 1384489) (lf 1384489)) (node (lf 59929625468997) (lf 9297996775047603634216) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 1004418176631062564) (lf 1957999) (lf 1957999))) (node (node (lf 87970662154376) (lf 3187075) (lf 11408965674) (lf 87970662154376)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1080983764853276716) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896983) (lf 1044940128856637490) (lf 7986896983) (lf 7986896983))) (node (node (lf 87971199107220) (lf 963859940656201752) (lf 7748515314347014651954) (lf 87971199107220)) (node (lf 32439015923739) (lf 783709903146827800) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766869) (lf 9150548936441364922432) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 7305757406889440149516) (lf 13221666949)) (node (lf 4362346513) (lf 878307492667850806) (lf 4362346513) (lf 4362346513)) (node (lf 15503843527) (lf 9297996768450533867548) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404841) (lf 882810539720867852) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217707533) (lf 3539279) (lf 8117333094534983532580) (lf 42334217707533)) (node (lf 92919873962120) (lf 1117010366271782998) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071978770998018190) (lf 8855364989270316662824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 1044957720237375526) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190542357) (lf 734170311808974864) (lf 11945836594) (lf 46731190542357)) (node (lf 133603213598867) (lf 7896134284241535614992) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951430) (lf 7822347324439237607470) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417144) (lf 882810542942093372) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 1062970465587003448) (lf 14698111123)) (node (lf 68723839311931) (lf 7822257240352062128152) (lf 68723839311931) (lf 68723839311931)) (node (lf 827427) (lf 1080981565829988428) (lf 827427) (lf 827427)) (node (lf 8658034801) (lf 9127460872) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 8117477196528920117260) (lf 13356032135)) (node (lf 1368227) (lf 981886984287633466) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 9298113862040845713436) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 14966489108) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3375457) (lf 1044925280483213348) (lf 5301739535)) (node (lf 129205167022219) (lf 684626313297985552) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618214931) (lf 1116988373152940076) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 14966734898) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876933) (lf 107212048007184) (lf 108864268189756) (lf 10268876933)) (node (lf 31339772698647) (lf 7822122132363240767512) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 9298023804341949300790) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1062957277017636932) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 819747502097350696) (lf 909834882237677636) (lf 121506572230805)) (node (lf 16980123837) (lf 1116976278525280280) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 9298122900026426048596) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 6272631652368769122316) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 6567806579146423091212) (lf 1204359)) (node (lf 270363) (lf 113260637044780) (lf 270363) (lf 270363)) (node (lf 140750441922748) (lf 6715371533333206204444) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876133) (lf 105012487716872) (lf 1876133) (lf 1876133))) (node (node (lf 84122371432581) (lf 3506497) (lf 111060607123476) (lf 84122371432581)) (node (lf 100617059377319) (lf 113260637044812) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 9150368779262130241576) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 12819136548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 107763280150566) (lf 82209907356971112272592904)) (node (lf 25841409253391) (lf 9150341744470226436112) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933397) (lf 119852807847980) (lf 5704933397) (lf 5704933397)) (node (lf 16711983317) (lf 15839256684) (lf 16711983317) (lf 16711983317))) (node (node (lf 14429905047) (lf 107212584615960) (lf 127556905664586) (lf 14429905047)) (node (lf 31339772715033) (lf 864774695634173976) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 927847081589702720) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980484285) (lf 1062964973599031378) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 120955675049996) (lf 4630618117)) (node (lf 1826967) (lf 95668450983982) (lf 1826967) (lf 1826967)) (node (lf 11953940561512599404548) (lf 1134992876326191132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1004384090159480844) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3195211) (lf 8707745989688981749780) (lf 10403029131)) (node (lf 31338833174537) (lf 1117005970372755534) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 7896071247040891846696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194347) (lf 1062954526426628132) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3416479) (lf 111062083518506) (lf 5570453523)) (node (lf 63225610002451) (lf 7600923328666862616592) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832803989) (lf 1135043453861691436) (lf 14832803989) (lf 14832803989)) (node (lf 16712130791) (lf 107764957872184) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 990895278289027128) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9150368770466037219352) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297944788) (lf 954876376337989708) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056383) (lf 738665109437841416) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3260715) (lf 8117414146134136815628) (lf 1543577607)) (node (lf 10805813393) (lf 963877534855512118) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 9150449837458353291292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145189) (lf 1004413776973873164) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 107763145932836) (lf 81000834017446539126980612)) (node (lf 127554691580040) (lf 1117012567442522202) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523155985) (lf 8855392010868080934952) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380161132323209296) (lf 1004400584847409194) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10182981044251920580612) (lf 756694357259911184) (lf 115460666966066) (lf 10182981044251920580612)) (node (lf 1548467) (lf 9150539902853831098384) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 9150539919346505515054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1004413780195098684) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 954870333855924252) (lf 8117450201319434911804) (lf 1286173)) (node (lf 35738221912093) (lf 7600923333064909127704) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 1135026961187029068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 74772159856648) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541129293831) (lf 3506487) (lf 1062926485121794060) (lf 22541129293831)) (node (lf 24741763391493) (lf 105564055633984) (lf 24741763391493) (lf 24741763391493)) (node (lf 99739700883462732043010058) (lf 9298275991627431346204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 882810540257738772) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723143) (lf 3490145) (lf 8560136017098110894116) (lf 5301723143)) (node (lf 1053944578863022218) (lf 9150269686876188377104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020455122562727954) (lf 954863182198259756) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990867) (lf 14966816828) (lf 1990867) (lf 1990867))) (node (node (lf 117108525670533) (lf 954870333050617872) (lf 120958896275516) (lf 117108525670533)) (node (lf 65424633159703) (lf 9297861658262689251352) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765561280206010400794) (lf 8855392018564662329398) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 68727732019293) (lf 945864786217418822) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521223348365) (lf 92369916100648) (lf 990899676335702084) (lf 88521223348365)) (node (lf 532543) (lf 8855364980474223640600) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 9298140915524447191126) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 6936714439023520940044) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 7748371178268217606156) (lf 155653)) (node (lf 121508719763613) (lf 1080956280485314600) (lf 8707773038774536716358) (lf 121508719763613)) (node (lf 1564859) (lf 9298113859841822457880) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122609103093823) (lf 7315693637) (lf 7315693637))) (node (node (lf 9739988966106397196292) (lf 3359035) (lf 90169885884436) (lf 9739988966106397196292)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509461643) (lf 92364077367336) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3309923) (lf 909817290051633188) (lf 13892722831)) (node (lf 33538124898317) (lf 7084252365015470014480) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410819158163) (lf 1080966172666970156) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 13557555274) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 13153992772) (lf 3691192343)) (node (lf 135801968418983) (lf 756688305382555672) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 8855301948771138011194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227422780) (lf 1062972120894373958) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1597579) (lf 3195157) (lf 765688907835981836) (lf 1597579)) (node (lf 1319067) (lf 117660831105068) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 8855193845887406506012) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1004411577682149384) (lf 7986798663) (lf 7986798663))) (node (node (lf 92919001391241) (lf 3227973) (lf 7748434233061047418900) (lf 92919001391241)) (node (lf 100617059360903) (lf 119857706909772) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710733) (lf 7822239234749645635624) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 882810541331480612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3457393) (lf 129753513033766) (lf 79724190736521)) (node (lf 96218744414351) (lf 1080943082922672144) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 1117005965339246636) (lf 6241820693) (lf 6241820693)) (node (lf 2072789) (lf 1004410480989077554) (lf 2072789) (lf 2072789))) (node (node (lf 1677893641) (lf 837759151089598488) (lf 15838576720) (lf 1677893641)) (node (lf 66524816023577) (lf 981868287690637336) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 7822347334334842257472) (lf 6241755165) (lf 6241755165)) (node (lf 1056879) (lf 6051162634893771505672) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 846753699786588172) (lf 10000343173)) (node (lf 2214830105) (lf 981880387217866798) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 819740899189112860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 1004396184787566604) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 3375437) (lf 6272640672762163413028) (lf 13624369291)) (node (lf 57727112224777) (lf 1080980469741125716) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322785372643846045710) (lf 954855485617045544) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943791) (lf 1004400584578973734) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3473791) (lf 801734195918815274) (lf 12013723795)) (node (lf 12550856883) (lf 927820693310636048) (lf 12550856883) (lf 12550856883)) (node (lf 5839151127) (lf 7822284274044454305838) (lf 5839151127) (lf 5839151127)) (node (lf 16577781975) (lf 12818448440) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644171) (lf 756694358065217564) (lf 990899676335603768) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 7822239225953552613400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 1135020364117164108) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 8707628889501600137224) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 7748515293456293724172) (lf 10134560903)) (node (lf 864779649611399312) (lf 864793393975787578) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15570878660) (lf 981870486714155036) (lf 15570878660) (lf 15570878660)) (node (lf 16712081641) (lf 1044940126306500620) (lf 16712081641) (lf 16712081641))) (node (node (lf 702640716170477700) (lf 3359067) (lf 127554355527716) (lf 702640716170477700)) (node (lf 58827831877675) (lf 1135039060579942512) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448785) (lf 9298122875837170237480) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011731837160) (lf 891817740988891178) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108257235091) (lf 819744752043212816) (lf 13556596792) (lf 117108257235091)) (node (lf 1548453) (lf 9298275985030361579536) (lf 1548453) (lf 1548453)) (node (lf 712729) (lf 7822257256844736544822) (lf 712729) (lf 712729)) (node (lf 8255135803) (lf 1004411581708681284) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1080971123422527516) (lf 8707773033276978577468) (lf 51131384569869)) (node (lf 12953559227) (lf 9150449835259330035736) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 9150539936938691559502) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 990866690986868744) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 6272640659568023879692) (lf 77978150488493595035746308)) (node (lf 121508719730829) (lf 95668450738220) (lf 8707809069770579001418) (lf 121508719730829)) (node (lf 35738222010401) (lf 9298122867041077215256) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908965) (lf 860277697908342792) (lf 1908965) (lf 1908965))) (node (node (lf 9740061028098951421956) (lf 3522875) (lf 7748371182666264117268) (lf 9740061028098951421956)) (node (lf 1026913085091496068) (lf 981891934036115520) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1053955576127045770) (lf 981877083783659560) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 1004423673115541524) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3228009) (lf 93469628776486) (lf 13892706439)) (node (lf 59927477723173) (lf 756683905188560912) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 927847081589604396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040051) (lf 1826896) (lf 2040051) (lf 2040051))) (node (node (lf 10268893319) (lf 1134996725959720976) (lf 129755526299716) (lf 10268893319)) (node (lf 1107989974220161190) (lf 8043537104443686584344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 981886979388571706) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 1062960575552520266) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1089541) (lf 3408153) (lf 97865930522636) (lf 1089541)) (node (lf 1826977) (lf 136352529055788) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 85767007600668) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 122604673957896) (lf 16577798375) (lf 16577798375))) (node (node (lf 6198790635083801870468) (lf 3162439) (lf 1062930883168108564) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 138549404860492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625501773) (lf 7084387486198430908456) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168874) (lf 909832139095752740) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 79724123619464) (lf 3252619) (lf 8707745999584586399782) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 7600842263873569800208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832804051) (lf 1135023662652096556) (lf 14832804051) (lf 14832804051)) (node (lf 8121147507) (lf 1004413779524010034) (lf 8121147507) (lf 8121147507))) (node (node (lf 84626873552489231146975240) (lf 107212584878104) (lf 129757942218856) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 6715398552731947221016) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8855392024062220468288) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 8559919828922833928200) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 990868890009927692) (lf 11074117765)) (node (lf 2214797329) (lf 1135002774548742190) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 7600896313666168111132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 105012756152332) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 15944059559941) (lf 3408207) (lf 6936741473815424745508) (lf 15944059559941)) (node (lf 128104447402149) (lf 981902379597906006) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071978770998051014) (lf 1116985074618302504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 122606687223846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 92369916026920) (lf 846770193803214890) (lf 14161436819)) (node (lf 16308986035) (lf 1116971880478769168) (lf 16308986035) (lf 16308986035)) (node (lf 135804116164807) (lf 981880382318805038) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 127556167467064) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 1062960569982206008) (lf 12550643867)) (node (lf 1548349) (lf 9297978751853001097240) (lf 1548349) (lf 1548349)) (node (lf 1585337443753263136) (lf 1117009263874179148) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 8658067569) (lf 107761266884616) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 15570878600) (lf 8855364982673246896156) (lf 15570878600) (lf 15570878600)) (node (lf 9150666052579048063144) (lf 1004393986301149204) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 85771571798148) (lf 3178845) (lf 846766893926121508) (lf 85771571798148)) (node (lf 102816082649227) (lf 6198790635077291409424) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 9298239969427482083368) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 1004423674591936554) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321931657349) (lf 864780748316999696) (lf 15570108472) (lf 86321931657349)) (node (lf 1499191) (lf 6862891440528599253016) (lf 1499191) (lf 1499191)) (node (lf 8120868889) (lf 7822284278442500816950) (lf 8120868889) (lf 8120868889)) (node (lf 16980598971) (lf 1004418178778546244) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 8707854098070271393852) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 963853888912982040) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 9150666037728258162766) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 666609714423037964) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 747674509326467084) (lf 1335429)) (node (lf 8117414157133615939724) (lf 107215269134380) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 9298239960631389061144) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 9127321608) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325703) (lf 3408193) (lf 9932570644) (lf 92919001325703)) (node (lf 56628540153895) (lf 1116999922857476160) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140427) (lf 783718699239850024) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727060930637) (lf 1004393987374891044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 3178861) (lf 97867675353126) (lf 44531361898509)) (node (lf 11068532865973856059404) (lf 7600815242275805528080) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1744981) (lf 113254932774956) (lf 1744981) (lf 1744981)) (node (lf 16980582629) (lf 14967079004) (lf 16980582629) (lf 16980582629))) (node (node (lf 14429642899) (lf 756694357796782104) (lf 129755660517446) (lf 14429642899)) (node (lf 35737953558569) (lf 783709901133545496) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869853) (lf 8043735281518988918842) (lf 6241869853) (lf 6241869853)) (node (lf 17249050845) (lf 129757338239056) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 111060070252556) (lf 4630585349)) (node (lf 1826971) (lf 837765199141748782) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 981870486713892892) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1062954524547579912) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3293511) (lf 7305793440084505690132) (lf 2885902347)) (node (lf 31338833174565) (lf 981897979403911246) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 864783492532666408) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 990896932388569124) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3219847) (lf 103365502009386) (lf 1204243)) (node (lf 1466419) (lf 7084387473004291375120) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1117012562409111596) (lf 14295916693) (lf 14295916693)) (node (lf 7986896951) (lf 1062954527366152242) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122707067016) (lf 963877532842246168) (lf 882808885621522488) (lf 84122707067016)) (node (lf 67623924949035) (lf 7600842268271616311320) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733455517) (lf 9150566950839874437184) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056439) (lf 8707529810309797806088) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 7453331359479384997900) (lf 13221798021)) (node (lf 270353) (lf 927841589735833654) (lf 270353) (lf 270353)) (node (lf 13893165191) (lf 864776895462899740) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 891817738975625228) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740957888517) (lf 3211601) (lf 97867541135396) (lf 24740957888517)) (node (lf 127554691580068) (lf 1117010368419266646) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092016033906830) (lf 9150512894450206359592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 1062972118746890278) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182728842672787832836) (lf 878285499884830736) (lf 103366038880306) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 8855364976076177129488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 999917328870719638) (lf 9150512897748741242926) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130793) (lf 1004410481660166204) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627467) (lf 89620667269148) (lf 1062977062656868408) (lf 12550627467)) (node (lf 33539064438813) (lf 9150422813661565763608) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 1117010363385823308) (lf 876647) (lf 876647)) (node (lf 1056889) (lf 127552476479496) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7305658333200028598407) (lf 3326259) (lf 8707773006888699510796) (lf 7305658333200028598407)) (node (lf 1400995) (lf 1080966176089964602) (lf 1400995) (lf 1400995)) (node (lf 50032947060747) (lf 8043744272225569259548) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255266891) (lf 860285395295158292) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154239499) (lf 3408225) (lf 1062939679261130788) (lf 3154239499)) (node (lf 837765199679471754) (lf 7822104113566684741648) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 837769590141796396) (lf 63227757748243) (lf 63227757748243)) (node (lf 7718199347) (lf 1564728) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108257235077) (lf 927831143100301328) (lf 111063291478076) (lf 117108257235077)) (node (lf 30239992635415) (lf 8043483061248158040088) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1080963973643862070) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1062972120760156228) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 837761900606865448) (lf 7748542345840383574084) (lf 103914386186381)) (node (lf 139101174472861) (lf 1134990677303197720) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 9150666041026793046100) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 90169349013516) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 765688906225369100) (lf 1335431)) (node (lf 270351) (lf 113262784528428) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 6862945485923151052828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15369543845) (lf 122604673761288) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731907717) (lf 3522881) (lf 9932767252) (lf 9731907717)) (node (lf 96218610196615) (lf 113262784528460) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 6863008542915004121128) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 14966620196) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10035389073414974177288) (lf 3342701) (lf 111061815083046) (lf 10035389073414974177288)) (node (lf 61026049810471) (lf 9297915697060171284496) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 131948912148524) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040037) (lf 15839518828) (lf 2040037) (lf 2040037))) (node (node (lf 7896026202252887867526) (lf 783715955561054232) (lf 129755928952906) (lf 7896026202252887867526)) (node (lf 66524279136297) (lf 83567984345112) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820749) (lf 954868679756578880) (lf 6241820749) (lf 6241820749)) (node (lf 16980353213) (lf 1062972121699680338) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 127552744914956) (lf 2483200005)) (node (lf 1564815) (lf 927837191689322542) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 783712102170083356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 860277698176778252) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3244363) (lf 990873288056635412) (lf 11476770955)) (node (lf 57728185999399) (lf 1135020366734786638) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 8855301938875533361192) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1062972118612672548) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3506557) (lf 11409162282) (lf 10134659219)) (node (lf 63225878437907) (lf 7822284257551779889168) (lf 63225878437907) (lf 63225878437907)) (node (lf 14295802005) (lf 7084369475098456277038) (lf 14295802005) (lf 14295802005)) (node (lf 16712130775) (lf 122608700391480) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1116982327987077144) (lf 1044938474622779448) (lf 3959660571)) (node (lf 103916399648939) (lf 6863008534118911098904) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510666338460) (lf 963883575726948428) (lf 121510666338460) (lf 121510666338460)) (node (lf 2023663) (lf 6936714436824497684488) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 8707709956493916209164) (lf 2617319431)) (node (lf 12953329821) (lf 981884785264377910) (lf 12953329821) (lf 12953329821)) (node (lf 15637995717) (lf 9298023790048298139676) (lf 15637995717) (lf 15637995717)) (node (lf 132506789388457) (lf 122604942393356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000834017453136196747268) (lf 3277139) (lf 108862657576996) (lf 81000834017453136196747268)) (node (lf 127554691563656) (lf 1135026963804553306) (lf 127554691563656) (lf 127554691563656)) (node (lf 7583965263) (lf 9150539916047970631720) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188991568) (lf 122606955462698) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182981046450943836164) (lf 878294295977984016) (lf 129754318340146) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 8855401004873196158992) (lf 12013838485) (lf 12013838485)) (node (lf 712789) (lf 9298113871936450363438) (lf 712789) (lf 712789)) (node (lf 8389615707) (lf 1004418178241675324) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 7453376421863937851452) (lf 51129237069837)) (node (lf 68723839311917) (lf 7822284261949826400280) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 1117024657037197388) (lf 1892581) (lf 1892581)) (node (lf 1056833) (lf 990866690986672136) (lf 1056833) (lf 1056833)))) (node (node (node (lf 13745036271621) (lf 3178809) (lf 8560235083095773691916) (lf 13745036271621)) (node (lf 55528357437477) (lf 107215269232704) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 783718697226567720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1004410478975811604) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301985295) (lf 3514795) (lf 8707709969688055742500) (lf 5301985295)) (node (lf 8633913991695749628042) (lf 9297843639466133225488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953392339) (lf 1116992771199516716) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990835) (lf 13154902084) (lf 1990835) (lf 1990835))) (node (node (lf 14295474325) (lf 963859940119330832) (lf 127555966140476) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 756688303235072024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 9150539923744552026166) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727732019261) (lf 1004418178912763974) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914654638229) (lf 954855490918711336) (lf 1062957271447371844) (lf 103914654638229)) (node (lf 516155) (lf 9150512885654113337368) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 8117306059743079727116) (lf 90119)) (node (lf 103914386137229) (lf 1116985077504344104) (lf 990902974870585418) (lf 103914386137229)) (node (lf 1564855) (lf 8043744270026546003992) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 860264503768612872) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740061023700435124228) (lf 3391803) (lf 6567779561946705330196) (lf 9740061023700435124228)) (node (lf 10773348923200854310916) (lf 963875884313002048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768011) (lf 927833887449907240) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 122605479264276) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3342691) (lf 8117477209723059650596) (lf 11745222795)) (node (lf 59927477723179) (lf 702640711807500304) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605361377491) (lf 1116994970222805036) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 14966931530) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 115461874925636) (lf 5838675991)) (node (lf 135801968418967) (lf 7600815246673852039192) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 9150449853951027707962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 122609103142986) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1335443) (lf 3277077) (lf 7748398199865981878284) (lf 1335443)) (node (lf 1319063) (lf 119857706909740) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 9150341751067296202780) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 909832137216704520) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268844169) (lf 3260741) (lf 846758097833099284) (lf 10268844169)) (node (lf 127005875364007) (lf 131952334995532) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140421) (lf 8855256902879259574312) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399416036) (lf 1004410480049553444) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520417976457) (lf 3482023) (lf 846767993437749286) (lf 88520417976457)) (node (lf 131403384971431) (lf 1116971880478507024) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704818709) (lf 963886874261880876) (lf 5704818709) (lf 5704818709)) (node (lf 1876181) (lf 891817741525762098) (lf 1876181) (lf 1876181))) (node (node (lf 3825410069) (lf 864780748853870616) (lf 129756465823826) (lf 3825410069)) (node (lf 66524279021593) (lf 1080947480969183256) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 8855365002464456196160) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 6272523563778688778248) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 882782497342423052) (lf 11074084997)) (node (lf 2214830097) (lf 1080959579020197934) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 9150404801462079504412) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 12818939916) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3391821) (lf 91270471270436) (lf 13624500363)) (node (lf 57728185999369) (lf 1080980471888609364) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920481182758551566) (lf 963862685006004264) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 122606687027238) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3506559) (lf 846770192461004842) (lf 14161207443)) (node (lf 12282388627) (lf 954842291477512208) (lf 12282388627) (lf 12282388627)) (node (lf 7986667591) (lf 9150449847353957941294) (lf 7986667591) (lf 7986667591)) (node (lf 16577781943) (lf 14965932088) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 89620667007004) (lf 1062957271447273528) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 7896026202248525037592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 963886874261880908) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 97865662087176) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8117450174931155845132) (lf 11208302727)) (node (lf 1335331) (lf 878307492936286266) (lf 1335331) (lf 1335331)) (node (lf 13289160840) (lf 1080949679992700956) (lf 13289160840) (lf 13289160840)) (node (lf 136905372803241) (lf 1062954524816015372) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 79174300680324) (lf 3391835) (lf 129753378816036) (lf 79174300680324)) (node (lf 58827831894059) (lf 1135043456478969976) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843418129) (lf 8855419032465845207080) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124990184) (lf 909832139498405930) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312403) (lf 878301992559493136) (lf 655416) (lf 10537312403)) (node (lf 1548437) (lf 6198808653873847435288) (lf 1548437) (lf 1548437)) (node (lf 8120885273) (lf 9297996782744185028662) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 909834889686761540) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 1116982328255512604) (lf 990895278289190972) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 9298023787849274884120) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 9298113889528636407886) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 1062924286098538504) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 91268860657676) (lf 1106053)) (node (lf 6936696433977169445004) (lf 100066497314860) (lf 8707854105766852788298) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 9150566928849641881624) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 1004392885984198664) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3277117) (lf 747678905762365460) (lf 84122371432583)) (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1080956277062205480) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 1044940126843371540) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892968591) (lf 3260777) (lf 6567806593440074252326) (lf 13892968591)) (node (lf 59926403915789) (lf 6715371526736136437776) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 1080969471201902636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980533461) (lf 14094426194) (lf 16980533461) (lf 16980533461))) (node (node (lf 12282175639) (lf 1135014318145765392) (lf 13288210502) (lf 12282175639)) (node (lf 1107989974220161174) (lf 8855193843688383250456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869909) (lf 1116994970222952506) (lf 6241869909) (lf 6241869909)) (node (lf 16980599005) (lf 1062972121162809418) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 872488965) (lf 3391773) (lf 9395699724) (lf 872488965)) (node (lf 1269911) (lf 138549404860460) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 927827290380140572) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 945860934235734024) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3211591) (lf 7305757411287486660628) (lf 1138699)) (node (lf 8486322021408760414342) (lf 138551552344140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 8855274917277769089064) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554371817700) (lf 1004413778584485924) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 87970662170764) (lf 3424633) (lf 1062940778772955174) (lf 87970662170764)) (node (lf 1071961176664260750) (lf 7084369458605781860368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 1080981565829988396) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 990896933328093234) (lf 8121147479) (lf 8121147479))) (node (node (lf 720660063086346376) (lf 927848735823216664) (lf 846774590507515954) (lf 720660063086346376)) (node (lf 33539064487979) (lf 6862972505321892069400) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 9150539929242110165056) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105583) (lf 8707493781512778776584) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 1044912086343680012) (lf 13221601413)) (node (lf 4362346521) (lf 837769597188259894) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 8855274910680699322396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 122604942196748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3457359) (lf 7453250307880231714852) (lf 24740957921293)) (node (lf 128104447402121) (lf 1080981569252753494) (lf 128104447402121) (lf 128104447402121)) (node (lf 999912930287337614) (lf 1134999473396219944) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 1004418176765280294) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 95668450910254) (lf 8117414162626811232298) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 1134986279256686608) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 1080959575597350958) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147449) (lf 129755190755384) (lf 8121147449) (lf 8121147449))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 120952453726264) (lf 14698127515)) (node (lf 35738222026797) (lf 7084387477402337886232) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1135023662652096588) (lf 843877) (lf 843877)) (node (lf 1056893) (lf 108860778528776) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 909804095912099852) (lf 11208417415)) (node (lf 417827) (lf 954870335869190202) (lf 417827) (lf 417827)) (node (lf 15570862216) (lf 8043735265026314502172) (lf 15570862216) (lf 15570862216)) (node (lf 1925227) (lf 1004396185324437524) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3277149) (lf 90165322645540) (lf 1171471)) (node (lf 129205167055019) (lf 6715299469142098378768) (lf 129205167055019) (lf 129205167055019)) (node (lf 63227757764691) (lf 9298275998224501112872) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 1062972119015325738) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 878307490117713936) (lf 15838576696) (lf 10537345173)) (node (lf 31339772796967) (lf 7084252369413516525592) (lf 31339772796967) (lf 31339772796967)) (node (lf 991257) (lf 8855301946572114755638) (lf 991257) (lf 991257)) (node (lf 16846315739) (lf 1004423676336767044) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 92369915838504) (lf 7453376426261984362564) (lf 86322065875085)) (node (lf 139100906021021) (lf 981868287690899480) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 8855401042256591503444) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 666609716033650700) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 8707610877302113878028) (lf 1597573)) (node (lf 8117414155484147122316) (lf 10939367468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705568800) (lf 9298275989428408090648) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676901) (lf 12818907144) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 3440961) (lf 103364025614356) (lf 10268778631)) (node (lf 88859811084653856798556166) (lf 1135012670153392192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162635) (lf 7822203205952626606120) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 860280998322323492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 3195245) (lf 11140530214) (lf 44531361882121)) (node (lf 11068532865973856010252) (lf 7895963147455695224848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6241820755) (lf 116553870311468) (lf 6241820755) (lf 6241820755)) (node (lf 16980582613) (lf 15570821224) (lf 16980582613) (lf 16980582613))) (node (node (lf 12282159239) (lf 878294296514854936) (lf 13556645962) (lf 12282159239)) (node (lf 35737953558553) (lf 819738698689380376) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 8855392020763685584954) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653501) (lf 1004423677276291154) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 9395896332) (lf 1409392645)) (node (lf 1237135) (lf 864786796906020910) (lf 1237135) (lf 1237135)) (node (lf 11953940565911115702338) (lf 1080949679992438812) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 1062972116733624328) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3342663) (lf 7748515297854340235284) (lf 5033517067)) (node (lf 22542605918217) (lf 1080977171206242382) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 7600923341861002149928) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 1004423674189283364) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3375485) (lf 107763548586026) (lf 3422724115)) (node (lf 32439284424723) (lf 9297996761853464100880) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832804037) (lf 1117024657037197356) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 1062972119552196658) (lf 7986667575) (lf 7986667575))) (node (node (lf 87971199107208) (lf 981891931351760920) (lf 909830483788398648) (lf 87971199107208)) (node (lf 94902964506261946789871642) (lf 7822203197156533583896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766813) (lf 9150666030031676768320) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 6272631650169745866760) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3424553) (lf 846753701128798220) (lf 1105927)) (node (lf 532513) (lf 954863187500105782) (lf 532513) (lf 532513)) (node (lf 15503909063) (lf 7600923335263932383260) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915945) (lf 1004411577950584844) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217805837) (lf 3244369) (lf 11006312484) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 1135024766928781398) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465229) (lf 9298086847040151207976) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510992464) (lf 12819185706) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980732527781374738436) (lf 734172510832263184) (lf 107764085456946) (lf 83418980732527781374738436)) (node (lf 12685041829) (lf 9150512881256066826256) (lf 12685041829) (lf 12685041829)) (node (lf 1108007568553951382) (lf 7896161322331974303790) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018089) (lf 891817742196850748) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111115) (lf 107212853313564) (lf 7305793462074738245692) (lf 14698111115)) (node (lf 68723570860077) (lf 9297996766251510611992) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 1080983764853276748) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 129751499767816) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3359031) (lf 990868890010124300) (lf 1122313)) (node (lf 1466531) (lf 1116999922454822970) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 9150566931048665137180) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 105013293023252) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3440993) (lf 846766895268331556) (lf 5301723147)) (node (lf 1053944579064422562) (lf 7895891089861657165840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102157552558725185994768402) (lf 864791188308672556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023667) (lf 1826872) (lf 2023667) (lf 2023667))) (node (node (lf 14295441557) (lf 927848735286345744) (lf 12617121852) (lf 14295441557)) (node (lf 65424633258023) (lf 8855139800492854706200) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1116992771199696950) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 909835989198389318) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 864783498371137576) (lf 8117477227315245695044) (lf 121506572230797)) (node (lf 16980091037) (lf 7822347312344609701912) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 9298239993616737894484) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 6567779557548658819084) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3490065) (lf 6936741460621285212172) (lf 1597575)) (node (lf 221199) (lf 116559171977260) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 7084306414808068325404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 882810539452432392) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 3547567) (lf 120956211920916) (lf 92919001325701)) (node (lf 127005338443943) (lf 116553870311459) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 7084369471799921393704) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 1004400584444756004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389081661512728588) (lf 3285391) (lf 11140726822) (lf 10035389081661512728588)) (node (lf 11142112669538808283150) (lf 837748699420786704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995624981) (lf 136347495530540) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040021) (lf 105015306289202) (lf 2040021) (lf 2040021))) (node (node (lf 1253401) (lf 878297595049787416) (lf 14093533264) (lf 1253401)) (node (lf 66524279136281) (lf 927825091356885016) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 1080969471202000960) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 1062972122370768988) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 129751768203276) (lf 4630683653)) (node (lf 1826959) (lf 954858789453594670) (lf 1826959) (lf 1826959)) (node (lf 97926681115943859833552900) (lf 7822203199355556839452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 1004392886252634124) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3260747) (lf 8117513229723985657876) (lf 13624254603)) (node (lf 57727112241161) (lf 1135020368882270286) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 9150449844055423057960) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 1004396186532397094) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3539325) (lf 120957688315946) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 8855301925681393827856) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 990909030104334484) (lf 7822239238048180518958) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 122608834625592) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 1116999920173121560) (lf 1062952873400696888) (lf 6107144219)) (node (lf 103916399583387) (lf 7084369463003828371480) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763703452) (lf 981897974504865868) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023647) (lf 8707601867903835865096) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 7305793435686459179020) (lf 4764803079)) (node (lf 10805780625) (lf 1080963977066709046) (lf 10805780625) (lf 10805780625)) (node (lf 13356277897) (lf 927827290380402716) (lf 13356277897) (lf 13356277897)) (node (lf 16712016101) (lf 945860934504169484) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3342675) (lf 111061680865316) (lf 86321394720907)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 9298113868637915480104) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 1004406082405629994) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981046451145187332) (lf 89619861700624) (lf 12616958008) (lf 10182981046451145187332)) (node (lf 1466533) (lf 9150548910053085855760) (lf 1466533) (lf 1466533)) (node (lf 8120885333) (lf 9150548926545760272430) (lf 8120885333) (lf 8120885333)) (node (lf 8389615675) (lf 1004423675799896124) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 981874339434151964) (lf 891816085681651772) (lf 33537050976269)) (node (lf 68723839311901) (lf 7896071238244798824472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1135039055815114828) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 1062924286098341896) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541129293829) (lf 3211577) (lf 8707809035685718540300) (lf 22541129293829)) (node (lf 10773096719422698307588) (lf 927847087293972544) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233316286277107722) (lf 819747494782402600) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 891817739512496148) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3539297) (lf 7453367401470543560740) (lf 9731956875)) (node (lf 33538124898341) (lf 6198808649475800924176) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092925651) (lf 864793387331960876) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 14966882372) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 963877532305375248) (lf 129754989428796) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 6715371531134182948888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191309338) (lf 9150666024534118629430) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68726792364093) (lf 990900782491205702) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 963862690173468712) (lf 8117513256112264724548) (lf 121506840682645)) (node (lf 516151) (lf 7896161310237346398232) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 9298276023513268551766) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3227913) (lf 8560027917512914272268) (lf 155655)) (node (lf 121506572181645) (lf 1116999921246863400) (lf 1044946171204337738) (lf 121506572181645)) (node (lf 1564847) (lf 8855401009271242670104) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1004379691844468744) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098481635332) (lf 3473723) (lf 738671706507608084) (lf 9740061028098481635332)) (node (lf 11342749829) (lf 963877535526600768) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173398212802) (lf 954855485616783400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3178857) (lf 990882084149657636) (lf 13892706443)) (node (lf 59926403964941) (lf 9150287701274697891856) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 1135009369000722476) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980582643) (lf 655423) (lf 16980582643) (lf 16980582643))) (node (node (lf 5838921751) (lf 1116982327450206224) (lf 120959433146436) (lf 5838921751)) (node (lf 135801968320663) (lf 7822176175558769311768) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 9298023806540972556346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020088513050138345532) (lf 1004418179181199434) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3293461) (lf 8117333081340843999244) (lf 1597587)) (node (lf 1319055) (lf 131952334995500) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 9297915703657241051164) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1004413776705437704) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342585993) (lf 3293509) (lf 81369229623316) (lf 11342585993)) (node (lf 6715398561535624495238) (lf 131954482479180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 9150404808059149271080) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416036) (lf 891817740586237988) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 720655664502898824) (lf 3506545) (lf 7453367402570055188518) (lf 720655664502898824)) (node (lf 131403384971407) (lf 1134986279256424464) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 1080980466318344236) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461781422292) (lf 1004411580500721714) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 3825475609) (lf 878307490654584856) (lf 127558113624156) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 1116976278525018136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 9150512907644345892928) (lf 68725718556749) (lf 68725718556749)) (node (lf 14093889000144529899582) (lf 76974940848136) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 909804095509299212) (lf 13221568645)) (node (lf 4362346525) (lf 1116988376039227438) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 7084387479601361141788) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004648) (lf 14966423564) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 93469494558756) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 1117009268907638868) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920481182758518798) (lf 981877083783921704) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040911023) (lf 1004410480183771174) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3539327) (lf 1044928579018096682) (lf 12013756563)) (node (lf 16308953267) (lf 963849490866470928) (lf 16308953267) (lf 16308953267)) (node (lf 5839052823) (lf 927837185985052718) (lf 5839052823) (lf 5839052823)) (node (lf 16577650871) (lf 122609640030264) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 107212853051420) (lf 111056043720760) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 8855256894083166552088) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 981901273039798348) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 9127264264) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8707745985290935238668) (lf 13355786375)) (node (lf 303139) (lf 102265520750650) (lf 303139) (lf 303139)) (node (lf 127556637982856) (lf 1116978477548535836) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145129) (lf 1062972117002059788) (lf 16175145129) (lf 16175145129))) (node (node (lf 85771571798154) (lf 3473755) (lf 801730897383931940) (lf 85771571798154)) (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7583965201) (lf 9298140890235679752232) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541484) (lf 1004413778987139114) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117108525670547) (lf 837759150552727568) (lf 14093533240) (lf 117108525670547)) (node (lf 1351829) (lf 702645107706527768) (lf 1351829) (lf 1351829)) (node (lf 991317) (lf 864791189114060854) (lf 991317) (lf 991317)) (node (lf 16980599019) (lf 1004413780731969604) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 1116999920441557020) (lf 1044938474622943292) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 927825091357147160) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 8855401038958056620110) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 8707908112678497615880) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 6936723446222775697420) (lf 1138821)) (node (lf 8117288054694580748428) (lf 102265520603180) (lf 1062970465587003472) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 9298140881439586730008) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 1004393985495842824) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3350935) (lf 93468420816916) (lf 92918464454791)) (node (lf 30239724216359) (lf 1080971125838446656) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1116985074618040360) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 1062954525352886292) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 765703199876530214) (lf 7600842263877932630150)) (node (lf 59927477723149) (lf 7084306408210998558736) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206032956583854226) (lf 1116998268757737516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072819) (lf 14966997074) (lf 2072819) (lf 2072819))) (node (node (lf 14429659287) (lf 734172511369134104) (lf 120959567364166) (lf 14429659287)) (node (lf 1107989974220062870) (lf 9150341748868272947224) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869901) (lf 1135009369000869946) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180221) (lf 122609640030288) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 103363488743436) (lf 1409359877)) (node (lf 1269903) (lf 138551552344108) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 954848888547016732) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1004418174752014344) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3227975) (lf 846758099175309332) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 954876383787122766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 9150422822457658785832) (lf 59928820162573) (lf 59928820162573)) (node (lf 138554573168868) (lf 945860936114782244) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 87970662170760) (lf 3449251) (lf 97867943788586) (lf 87970662170760)) (node (lf 1071961176664227982) (lf 819734302119346192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 1117010363385823276) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 1004423675128807474) (lf 8121147447) (lf 8121147447))) (node (node (lf 720660063086346376) (lf 954870333587488792) (lf 7748479285549995622450) (lf 720660063086346376)) (node (lf 67624059232299) (lf 7084333434206809341976) (lf 67624059232299) (lf 67624059232299)) (node (lf 105181121517887267174711324) (lf 9298113881832055013440) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105567) (lf 81372987424776) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 1062926485121597452) (lf 11074183301)) (node (lf 270361) (lf 864791194952532022) (lf 270361) (lf 270361)) (node (lf 14430101703) (lf 9150422815860589019164) (lf 14430101703) (lf 14430101703)) (node (lf 16175145191) (lf 860290892316508172) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143965709) (lf 3490127) (lf 765702101975515172) (lf 42333143965709)) (node (lf 128104447385737) (lf 1080981571400237142) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978770998050958) (lf 7822347321140702724136) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 1004423674323501094) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 138549404860483) (lf 8707709972986590625834) (lf 1220629)) (node (lf 133603213631667) (lf 7822347307946563190800) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 1116988373153185838) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 129757338239032) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550627475) (lf 864780749122306076) (lf 129749620490296) (lf 12550627475)) (node (lf 35738222026781) (lf 837753098675372056) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 981902372551442508) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 111059801817096) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3277107) (lf 7748542315054057996300) (lf 13355901063)) (node (lf 1351843) (lf 963877535123947578) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 8855392004271011168284) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 12819005460) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3318163) (lf 990882084149461028) (lf 3154255887)) (node (lf 129204361715851) (lf 7084234350616960499728) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026216531) (lf 954858784151683116) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 12819251250) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525703317) (lf 89619861962768) (lf 107764756545596) (lf 117108525703317)) (node (lf 31339772796951) (lf 702645109854011416) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248285167640) (lf 9150449851752004452406) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846315707) (lf 1044942878508122180) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 783718705078321192) (lf 8707755023276515573828) (lf 103914386186389)) (node (lf 12953559197) (lf 1080947480969445400) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 9150548947436481200212) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 8559955859918876213260) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 93467883945996) (lf 1138823)) (node (lf 8117414157133615890572) (lf 13086851116) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115624304800) (lf 756690502258327580) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876165) (lf 1004400582565707784) (lf 1876165) (lf 1876165))) (node (node (lf 11342520455) (lf 3473729) (lf 107762072190996) (lf 11342520455)) (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 8855220874082240544808) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722466349) (lf 1004396186398179364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 103365233573926) (lf 10035172900632860393480)) (node (lf 1433647) (lf 8855193839290336739344) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 117653516156972) (lf 5704933445) (lf 5704933445)) (node (lf 2072825) (lf 15571083368) (lf 2072825) (lf 2072825))) (node (node (lf 14429642887) (lf 89620398571544) (lf 120959835799626) (lf 14429642887)) (node (lf 66524816023607) (lf 837753097467297816) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 9298276008120105762874) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980484317) (lf 1044950575089516626) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 115458116829196) (lf 2483134469)) (node (lf 1564823) (lf 878307492130979886) (lf 1564823) (lf 1564823)) (node (lf 11953868503918561476612) (lf 1116978477548273692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 860268902083624972) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3162443) (lf 8117450179329202356244) (lf 9597722763)) (node (lf 57727112241189) (lf 1080977173353726030) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 7822284270745919422504) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1044940127917113380) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3391869) (lf 108863060230186) (lf 5570207763)) (node (lf 63225878470707) (lf 864770298393133072) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 1135039055815114796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 122608163455032) (lf 16712130803) (lf 16712130803))) (node (node (lf 87971199090824) (lf 1080953530968047640) (lf 103359462211640) (lf 87971199090824)) (node (lf 94905178124558541550665754) (lf 7895990173451506008088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 9298276011418640646208) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056415) (lf 90169080578056) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 7748479264659274694668) (lf 1006706695)) (node (lf 10805813401) (lf 963870386754863158) (lf 10805813401) (lf 10805813401)) (node (lf 14430036103) (lf 8855301932278463594524) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 909832137485139980) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 103365099356196) (lf 81000833945388945089052676)) (node (lf 1044928033423917192) (lf 1080983768276009050) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434573) (lf 7896161319033439420456) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242064) (lf 14966669354) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182981046451145187346) (lf 878287698908119056) (lf 11946033202) (lf 10182981046451145187346)) (node (lf 12685041813) (lf 8855391997673941401616) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553853078) (lf 8855392014166615818286) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477928) (lf 1004411581171810364) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14698373275) (lf 927831143905607708) (lf 7748515319844572790844) (lf 14698373275)) (node (lf 68723570860061) (lf 864774696439644184) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1117012562409111628) (lf 942187) (lf 942187)) (node (lf 1056881) (lf 846751500763332616) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 1044912086343876620) (lf 13745036271623)) (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 50033081278475) (lf 9298140883638609985564) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040960235) (lf 122605479067668) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 3473761) (lf 8117414159328276348964) (lf 3154239495)) (node (lf 1053937981793255562) (lf 8855121781696298680336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438002440724053245970) (lf 100060658843692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056435) (lf 12819333180) (lf 2056435) (lf 2056435))) (node (node (lf 10537312389) (lf 954852740864573456) (lf 115461338054716) (lf 10537312389)) (node (lf 65424633258007) (lf 9150287705672744402968) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398212635) (lf 9150512902146787754038) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 878307491728326696) (lf 8707773037675025088580) (lf 121508719730843)) (node (lf 1135012671898730652) (lf 7896134288639582126104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1597603) (lf 9150566962934502342742) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 738667308461096972) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 7305676342096147333132) (lf 1204363)) (node (lf 516111) (lf 116561319460908) (lf 516111) (lf 516111)) (node (lf 140750441922720) (lf 756690504405811228) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274567) (lf 1004410478170505224) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3178821) (lf 129752305074196) (lf 10268778629)) (node (lf 100616656707719) (lf 116561319460940) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625469003) (lf 819747496258879528) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824868412175078228012) (lf 105014366765092) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389081661512728584) (lf 3375473) (lf 120957419880486) (lf 10035389081661512728584)) (node (lf 11142328850567594852366) (lf 79169937834000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 46734814781461) (lf 138546787221548) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980418773) (lf 1004406082942500914) (lf 16980418773) (lf 16980418773))) (node (node (lf 1677910025) (lf 819744752580083736) (lf 14764703824) (lf 1677910025)) (node (lf 35737953443865) (lf 954846689523761176) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820701) (lf 1116998268757835840) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513899808129212) (lf 1062977068226936936) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 6936777489418304241676) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 954870335063883822) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369674949) (lf 6863008536317934354460) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642281) (lf 1004393985764278284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3293515) (lf 8707809040083765051412) (lf 11476787339)) (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806795) (lf 9298023796645367906344) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 12819152934) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3359103) (lf 127554758180906) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 9150449830861283524624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 9150404811357684154414) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 111063492804664) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644179) (lf 1134996726496591896) (lf 909834881834975288) (lf 3959644179)) (node (lf 138001394393259) (lf 819738700165857304) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553297944732) (lf 1080977167783411788) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 91268592222216) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 7453367388276404027404) (lf 4765048839)) (node (lf 12953329817) (lf 1116999922186387510) (lf 12953329817) (lf 12953329817)) (node (lf 15637995657) (lf 954848888547278876) (lf 15637995657) (lf 15637995657)) (node (lf 136904835899561) (lf 1004418175020449804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 86321394720901) (lf 3178841) (lf 11006509092) (lf 86321394720901)) (node (lf 32438747504683) (lf 1117024662070427760) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 8855401018067335692328) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419347177) (lf 882810541734133802) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657363) (lf 107212047745040) (lf 13153894456) (lf 86321931657363)) (node (lf 1466517) (lf 9150666003643397701648) (lf 1466517) (lf 1466517)) (node (lf 5839167513) (lf 7084387493895012302902) (lf 5839167513) (lf 5839167513)) (node (lf 8255332443) (lf 1044940129527726140) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 7748524327043827548220) (lf 51129237020685)) (node (lf 68723570745373) (lf 8043645190834743672856) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 1135043453861691468) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 8560136001704948105224) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3277113) (lf 8560280119092047478796) (lf 22541666230281)) (node (lf 10773348923201055662114) (lf 927848738507571264) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129207314800843) (lf 837761893560320040) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1004411578487455764) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3162467) (lf 882795692287361060) (lf 9731956871)) (node (lf 24741897609229) (lf 702640709660016656) (lf 24741897609229) (lf 24741897609229)) (node (lf 118211795902611) (lf 102259682132012) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 13289119814) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 981874338628845584) (lf 108864805060676) (lf 7822122132367603810436)) (node (lf 93696104730988573316399126) (lf 6862945483724127797272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 864793388137316410) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 1004423676470984774) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 103914654638221) (lf 963877533915988008) (lf 8707809066472044118084) (lf 103914654638221)) (node (lf 516143) (lf 8855392002071987912728) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 9298276025712291807322) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 7453223273088327909388) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p37968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac960929ea607186c9815351884600f40ac930508751436382850c994f329c9a84d059a0a316462783cd186d4d6e2e2874308aa155a9acc5c520f24d243a185568a1b052c2864bd397c62f4c1e68ba6a6af1f7c94f93450bf14d565038a93073e26f29a0c42f0d0e17e2682d3411a1e0f3c6824d6f8bd2007415643c588060f12653cd6f073e0e546534d6f997a0e646b7535380a6110a9a8cbc9171e0e4c5f1534fa686095c1168210a69b0504287534b802a0074055534980ca0ab29a3c5c30b8a14229a2c6370c661f1219fc26d067d4d0e12b81aca6830f4c1ec8d84a67f0c3c7f9533d8ed60f1294fc7df253d4cee218850ca673185407553378c3e01743238087266b243c405c8ef10154ace138862f0551106e200825f07e2106a92dc0ef07fa1ad43eb84e725661b64431d25b10c54cce07783208c4b189437783750bb20a5c3fe8904878f100c1e3533188061dac1e3532f8d0e031417c432f880e0cba996c40104b6105a995d017205e0c1481e53298bfe191a993c32b264b1b1c36185f8a64715042b74437884610da98ec26b015e0ba298dd31b263a419424d9080a63b4c6c98e849920cd4c862ff843aa63f09bc1c682aea63b127c98dd07320e212c482f53199f8e04548165317a126068c7e353158f661ea43ab53139baa16446ee5311831e1552987c4a1093a4802984c03926114c36111822d035d4c2e13580b505d14c26301843c914f23bc4535307844608b40da482791de209a982c8a91053223c414530380a603aa83cc63920f14c0635a83ff01de0c7a2cac7cb0eb61a4c2ca87850dae24dc49c8920a5ff040409652fd87e64bee3f0841c88271f341fc825507b6104a97cc6b50d2a1b5a97bc7cf08214bd63eb84e70b954bce130841ca5e3108c253860308714bbe96087dd0f8921b621685c70b8a1162098c93110d904ae0988227025506de2fc87070d4906ce0d98225036d4bb60a5851086f70ff41bd52eb806610e404192e9900a2282973c55b0ac62fa2972c60f01d54a961fc92a4a5c700cc21c52e1885a01ac0868458a5bf156c2b18c02a5bb183c96dc04b01d54b6605e8488a5af07340e48488a5ab17143578029038e08fa969c4e709b62d0a968c891259f250443152cd8b96079c965c8f3105b24e441652c984be4b1e0c781b4a58b1f5c35984c70db24b0e92d88c8a5831d9c3b285f8a57f098491ac101025d47ee86f911d056a3f42145c67f0d9503ae137828a81cf039c00780ea855709c415551f1817a122a83cc271246941b68d1849b2329107e20087e5083d418683691fb20c247c2836d06d093a126c83c506da41212d483652bd8d06122c24380210eda17e295dc401083d4ae63b485b50f3d4ade0de857ca0c3128c24d9060a56b1ad436c52b38d6a0a3c19044cf8b8e043426752b1817a1232957c76d0a021612907d20f23f612cc83c520f896212dc83051f9a0ea483c25a91f8a55b182433d86a8a557095495292a98b96226447cc8fb11f14a9e1fe8393254b095420a52a3809204ec01452a1831a097c0da529f8d721f1210bc5730926373a10ac2150446085a945c5d925161a7a94ec39f0732359a141c60105054a6e313805f08994a6612e81b4a52f021494ac843100b24cc40252938d7e1b9a948c26705054a3e48b8844a51b1fb444f528b922624c447f527f84ce00dc93f52898ce20c1c34e482584ae06c23fac8a50fea20940ad528781c207b40fc823ea50b10e434f92839146245e4958916a50307fc09280e0a4ff0c34142527d8e8e06641c648b7916e24c444f527b8e8e06642aa527982b649de4239275923a2092939c0db116e24c440752718ea61d543e2526f8d7a1b9a936c227044a0cbc3dd838ea4d719f42fc802305f149a635f832ea4cf1da42c2526381760382375c42f24c51b9637287ad0dd54996337849f0d3d498e34380c5091549863b983c2827b174c322413b827a04ec11f44cf8d92133a92fc4070659492e2e386c909a521462e384ce8ffb1ff442848b391de22ca42bd24b10ad49763d386d9127e496e4a0891e915724c445b47ed8fda22aa92cc8ab1262241a463c925118d22fe21588bea19b19c433790cca4af24c442b5255915a22e2929c49f230d49460c7823e91b71fd446d524f8c3e112a484c6470fe31fc4484486f8fea21ba456c7f11159493645b924b9262244a45fc6170a76110a194c40706511fe63fc88be909b24c442652498242491e47b881b924a206a922c25901be083a357c193032e00a2355c6af0bba1aaa921c195032200a2920c5c3020603fc01485030b0a160c341848aa47f062c0c48028883b100420e523d8ed207342c2523b81de047a91cc69901a212e291bc6e70c121ba291ac0710559087e10f821d0eba0ee43c292339106250449a480187f2104a3ffc6b509c21f5c07782530b9623c447b88010ffe238c40d89230afa047425186d6a463033408b522fa02e0c348a0522d9fe6439418390c6a45715a42b3855b181148a6112822d0425489e91391c3093a4722913c4a1096646fa912cbf10ac6374a911c257031a06d2910d221239612d48df5221894612748e2521f844e08bc109428184ce0a0290ed17d0da245ea90dd1bb0da246f290cc06900da08fa90bc04d088542f628b8521217948562118525086d484e1878305202d4846182830b218d) (ReplayFast.packedGroup 6 0x113c26887bb0aad1b5636d87a30da94fb612485caa7d7091c9f4c7d910014f9e40e8898a7cb171427d923ca7c7040492f431590020c544308896a7c31f6c40053dfa5ea4b2c0f553dd82024ee29edc7db255220029ecc18d03614f5e07884c4a7ab248c36c53d3837607aa9e8c041279f02f407453cd894e40c29e5c1eb2596172a9e4c7a110014f1e44d8928905720b441553c5873e10329e1c21d07714f06356938ca77f172c9dec8f9124d4eee4648816a7731afc92f53b78d92497a9dac6b706414ece08f9321a6421b62417c81b105d4ec646d88a4a75f1d6c2bd53ad846a06d29d5c7852753247447953a7a5ea491c08f53a5857a438a7d0c07f019a3e829d1c25b25754e8612984e301a2492692485caa7070184031823ea6b31fdc41e53578c1219aa9aac25f25754cfe273924925e94cce1108902a64f047436b9321903e24a2987c6bd09a14c2600b80aaa5f318249af52f78d7a1b82975c44f0aad4b8e078811ea59b1af437452c592461b5a95ec6bf0655222e44588fca55709c49ab524181fa4902943c049250d06de30881b6a50b108c94247ff8b1e1ffa196c271065918961348624a54f101c993529f84924b32940c42325d549b61389382a4d709c49ac524f8f964be291dc27324d5483e1fc92aaa3f3483c8fc523189b64b1290ac2452461329e251930e93ef12d4984499580664c824a3c767253d25164ca9354888710bc221494386164cfa4a0c3ff266524fe4fb8ca692730fe497b493788464b8a499c7e70dcd24c6114926c92571094927428384ce0a0a492c7db254d23ee020928091df10bc95e433d84da0cf213ec26704f910561fc8414863f0ffc18f42e984d60ba2173c26b05cd23a6128923a88931094224444d884a11321bec3fd06f90a5e1348296852b09a414a432187fe0c8218ec3ff063911ee213847a86ff0ff41bf427f84ce09fa142c26705090d06136834088230fe4208440f87f2103a206c3f9081910e62118438913b00f490a4435884610d221ec423087913de21484f68897109422544f5885213d241cc89d1071226e44e889a91172274445486b913a21aa40fc89d103d088647d8220906323ec41848cf91f6233a447c8fb11d1207647d881c8017223c005484b911e212a40ac88f10292036447880c90e7223c43947f791de1fda409c8ef1025248e4928922919b24944664867924a219a430c92510c1247649c893691cb24e447248c592722312442c9391109217e49c885e9203250448047fb92821fea471c94111c523264a088c8910725044414875928221d2476c91d11d9223648e888c90ff247443f48d59256235245dc92b11752046495881091c324cc47048d39266234a43ec93310f923fe49888fe8fd724c43f548d9926223623d3c9430f4d24164a387a6920725143d34901927e1e9a2ecc9010bb123fe47f85d8907f24142ec483d92061762110c83d044120ee41d8220907320fc1104835907208823fdc8350441002e3fd800a8fef1fdc00547f38fe6002a3f7c7ef00151fae3f5800aa73f014429b9398876b0fec1da43b787f60eda1dcc3fb077111e6213847888fb109c23e44f9885213e285ec52521794e062159380a6db0b2c9b6536588064d92933c5c324cd4d261389348a42f10ac90b535388564d4a988c5c526214d061399340a67b100c99e534d88624d3297ac25325e94e763ed92a4a61719d498552ff84c24bfa96bc42f25ad4b6621792d8a5db1c1497652b1885e4ac293fc60524fd47c621791f0a537109494d52af8b864aba934c40724d149862019260a47b16d491e432b880e0caa198c4070661134e2e384d285e709cc17942f784e60bda17ac27305e94e6e21792168b03170c2c053998856110a247c42f091d12262178488890f10bc24344cd8b8e1332265c5c7099513462e384d0871710141c5438f880a0e3a1c8c4050721142621885088793100c1e443c388060f0a1e0c40307810ab613882ac855309c415442af84e20aba17cc27305f1144621885108a1710c428542a784e20a9a2acc5c50ab1155e2e285568aab17142aa4389880a0e221c6c40507190d4e13a835285f709cc17d4459885a1162245c42f09151236217848c8a1f10c428745518b8a15422a9c5c50aa510662008418882f100420b45898b8616222c2c5c30b09160e2e185828b0f170c2c3537b885a4dea9a3c61525b54cbe21893469adf09cc99745f78bee35ba97ec25b25f949ee2e2927aa4fb101493e48bf80a222fa9cbc6bf0dd14e56097939380d20aaa9c8c2df218d0cb615382ad0c660cb241bc83704414e3e0ad892fa60a10ea42ac92f10a921de4978876a71b1afc371538b84ba04ba9c4c13526a14e1e12d841ca70b097c20e538380d2042415553818c26110a9bfc6a10d4617e29bec06500e211a29bdc0710c721162084c109020a00a221dc42308754de600a85e101d54dde202873d031a0e32969c4e125a54dd684e917903ba40e2286c4310a194dce203810124d14dc60c7935aa6df176c075536d84de18bc972800d05594dae0dd81e8a6d3092447e81e910672274419536784ba06b29b2c76b07854d8e35d86b90bf14d86202818d071124b6497892c93ef27dc9b08b81072e2df29b0c3a3073a32724fbc3a507360e845de4995a6c226541d189f6a6c30e941d089a6a6bf18bc335535d8bf2)) (q (ReplayFast.packedGroup 6 0x194aa79348927b0f5c49e55578b22375aaaad0e5058246aaaa9cfc722d60b0c86a555187de4cb26fec56d0ac637f2aa7d24300520d141c6554d865e1eb420e83e32879552e3578556aa93029c95f52a3817609cc9515547817603a2aa2cfdd034642aaaa1c04b05b5550681d830d21c554fe816830d21a954f606a903c986716442d28c32aa771a543c4553983321562a9bc59116f148363ad9400a3eb4c6c65391f5096a4832a9ac56d244905160a48145047d54ce34b86931a7131de2d085a30b1e31daa98c4fb0aa154bea9785a10b4a2dbaa97cbf30b462de2a96c17b041954ae1ab81b098e316842d1859b18e154a63d692baaa4f0fc4a495525801a005c0744b5589c613545aa55238806072c11f54af82161af4a57552183960f1aa8fc7a90ede1dcc91b85f8aa1b05bc0d754b385ee1b04a594d4faa1a353ca8ec4e109b637026a7cd4f29fd4f8612a889127c137aea8e8b5f96be13746f5551d89ce136c5aa551b8d920434268551985fe3a62a8bd0d7205e0bfc8995515879a504616f9410aa27117422d82daaa230b7c1e68763038a4f841dc88851125543e05d8d8caa1b353ca7d950b84b254260819503814e04ba6c6c67d05ed353e3ef92cd2a064bf412c87df2886540434586a12a1252346c68d4f09aa354c6d38d2304aa029c095812f019203b4a824d4f9b82353c6cf8d1d04aa1adc07d82df079a4f846c8d2d1063d36366c88d8caa130bdc05f80bb025952361f6948c9b2313546c8550784aa4f82a82c2df079a0c4c42e8861259e225c18f87a31001540e3ef9503169613749668dc0aa07135427192cd16a9540633386e4a9ff376c26a8deaa9f753ec5af84e1169553f60e5933ca9f7138c2738ddaa9f303347f952c58b5a1a4c3e5824909c2515c9629400a93b09143e580cf2939523e480948ea9ef03c412284dd29eb515ca79d247023952863eb82532941058e0b18173005120ee41d811ca9e3010407054ef89f61552a76c05b052d536636494d8a9d70ca411a8390a9d31d6c3c254e78b4a168463354e5919a23daa71c185044153860cc8556a9bf16749d5421f85be087aa00c7cd28015376084832ea9b710c421785829bef158c6fb54d9821a0cbaa6bc1cb042153562678d6f276d4c9e3e582450d2a033499354d390722342a68c075023d4eee9dd811ea99f4aec3d587ad298d24f60dd875d127a07aa9d5c69509ce1f3497a93ab258b23dc3d292c4a99b17fc21c54cb8092498aa64c18f25d5531614c832b06521eeca6247f9898e131430f87f908f9531e14c832f298b08d41c754c389f649ea9dbc10d276d530640a88a8a97f188432394bd8fe22282a5dc7b90f3d52e60269380a8f3100ca3c54b7a70602aaa5ac22f025d52ce3438850a963223c0de875b0442150c2bd53db84aa4f6a836d06d2305516ea2d84c4a95f114c26841e782a2079aa56c5cb248e5162a55c257042552a647288f2a94f20040f5883111315296078811ca94750ec21d54a18d6603c4993549fa3460c2c86f549d8d26517aa4dc2a3069a00a2979c7e725e54b5606f92d4a8a706eca295499838e07240145497839e08faa4ac18f0aad514e1eb9452a927098497d483b903620eaa48c8e51195523e48f86d6a91b072c998548b888a131aa38c6b501de2344464881f10d6247ca3854898d6a03bc47888f7259e206c4919471a60251c408e54878f561ecc3cf491b902a246aa42c7cf07b6511aa41d03920621264819548185be44caa3fc73f0f8951f6238947b8d6e1312a3cc76f078a1bfe37f87c4a8ef096ca3ac7e7083951ce35b831ea8e30c1c36b546f8c8e51b63f88842a8d71eb419747f98ff220f2a34c03901b5519ea3384b309424602a33d187093a465aa32c773078d518e12b81b4a8c313ec2c287b30aa9517e07786b5264d51761ee87cf1001516e9dd811ca84f0914a2b83d7284d5166077811ca8af16943e685caa56b23dc491881b11e24b3c07786b5256a250415e811ea8ab06eca29c75d0771514633e82f4a8871afc08086e9288604ba928c5c524a1513e3e7944aa89b1f9c374544b90021e14a24c91d1125511e12880d1283551160b5815f0051510e1669268a8830b7c1dc53ab8fae4eac97a543f8cce4bdaa1cc0cd287150f6194832f0d860be2a1dc84b115150e607782df023a4c04a1bd2cf102d50d611a81aca8671d8c238857ca863490c1c7542f814e04aaa16c0fb098d4f7e2d293dea8571dd42c453df8492139c06692f527be23dc10e881b023950a62c4858709f61702a13c75d0b4a1f34479891d0f05509612e8126a847139c9ed5421831a0e329ebc6b327ad507e077941aa83b0124071541b90024f9c08e43518ede0d42a0cc0ff025d0d460e783510791505e9e386d6927b1e14419c83312794b3633392cca82b040c0975413861a408aa08c1c50ec60ee2a07c2b5022d491612b80a5248a48fc0d7540d831a0e3aa05c0a52715502603282aaa80f040c26886e9280b117c09754038f9a168434c9401a756172a9ffc62f05554ff69f38800a7f707342c353f9843a1acc2624129845e04a29fbc88f12754f7e12493dea7eb095c0b7820ea7e7094c07886b30dae249c40e88cf023e131c03a844508c94f0e3ae924f0d6a0b7c48f92cf11064f0c18f421f8eba1e1410f8935259e0c7a9f8c9270db14fbe22784cc8db7) (q (ReplayFast.packedGroup 6 0x4a42702c05d010d37ae01d81a1057e558a367c6f9028214cc99d468f90861fc4ac2433ba9464a4219cc403080a0ce47088eef06760064276c6fb06a50cee7778efb0806101420382af0bce0d4c09f82a70562569cae5868f06763a9c7bc84ed1cf91a3e75c8f991d1e13b601f82830a3e528a19dc403080a101c15785e706a6007c30e85e5054e0ac474c842304ce00fc14188411092210c36787ed114e1fc419d8deb087610e43228f030d1e122c70288ff097613b42244e119ede3adc7cf8f31007e569c1af8f9706b23a347af851f061656da19cc3391e29176605d82fa86730ce474c8efb2b9600fc2ec8e331f0255e41588f4d0506210c3f8874f2b0917667148f032ba617643388ed48bb338a478185d90dda1bcc01f8405080e381415882a7055255e449580170bca38b43f6848d113e15fc21c84b11c613816ae9803f080a101c7128e111c5a0c041408849114e10e421d84b1096a144c71895eb1c09389601f8405080e019415785e506760a0442488a71e1a10e425884b51e2256d472245d99c5200fc2118e9504da176441f88ad109624ac15882829257572c2028407054e0aa4abc8055002e17947108e25091612ec4954e2988de38a46f54e95ab961014203861d0c3e0abc0328e209c531ee420187c3080a101c19d85e50d120abc00b82f29bd7126c01f8285107b212445384388677100c203830105ea3b5219cc26d2b96100c2028407107a0ac416182a705523a8c7538eb900aa005c2f285e70c3a108c01982fb1d2a19c419c8eab091612ec49587ed115a227c2ec89370de63acc75743398ce2108c1368403080a126c05a8439113e23fc3f5833b0672358241ed5931c523a8c75c8deb107a3aaa6f5c0330c3e017424d8439113e22a445087ed101a37aa41ec0330c3e0174212826d2ba63a54338945b121e20f432386ed0de63abc7598439113e22a43f6880d089a15940434eb3880a101c25884b51d6638ec29595eb8afe02f4287848d003257a62f282aea8b700cc30f805d1166202c453844d010e157c21d46cf80662124453893725e212d424d86ce9c53187c02e80311c520a0a367c61f00ba210442488430fda202c3f8892b010e0214322824b01e21b3ca2d55d38806101c912c687018a0bea714c8411092210c3f6880b1bd71fc422680870aca191a015c6171d7e10142038e29054e00ac05495d280573afc6f587bf2b9608dc2ab802b244a57763a59535abc654d45f552258f7e572c11b85570f621d5c9124e299bd63afc03295cb08d537ae3df8ebf2b9608dc2ab95dd00561f0c11d8229080a101c9598461036a199c33484d11c5204bc6f595e30ada2faaa37c601058251baaf2c67508f557760158ebf2bca5772af3cbf12bbf577c6ba55e5845201d4ae58237080a101c23592b30cd206d4af1c53f0ac24892af0c57318c5577e1ca839d1b3d577603a95dd2ba708dc11481af00a2574c9cc55dd80561efc75f95cb046e155c5f581a3035222fc73a55db826a0562aecc60128df51bc14155d78b1e30323ffc1c50ec61ffaaeac0310505574e11b822902ea06baae8c01701c9573e94a8086ab9b2d742b18af880573afc0158f08ab8b4a5414055c181f60882ac9d5cb1dfd3dd6576839715dd3b960d180869ca704d4ac94e379006021a015d5cb08061f0c11d8405080e1344ae0935327320034007801100560144023804d054e0abc15885e50bce195c17d848b06a638dc24b8e811eea3b947128eab1e52109413582ff015e017409a95c504f938de7318e371ca6392472b8e051c763904212826d026a017405a82832b8b1fdc42455c1ab825734ae287b9046214bc29a8584ab9b14d478884931e05572e20284072b9318e403882aeab8f00ec0d09592ab8b101420384870912570e2f28017055d57063e1823b080a101c268845108a60abaadfc67b256156f600b80e281b3210442488451156204c48b847b01b2137c34e55bb8352021aadcc60d273d56dea518284ab6b15fc95855b3816a19d423e55b19092209cad7c1a502b156b6105840308021e6c1fb55a98c2e56a267ec3d719f934ee69d839d175d56ae37c8726ab5314d490b55a788061014ad2c14b0e0a0d4a6dac67b0d4935b66da839d1ad9568e4358904ab43100c2038401179a2ebc16f8b98ab3f100c2039594ab3b343c1ca8cfaab37100c2039450ab3302bc06d5597815211b2acac0bb05e5564e0ac92770505564630f958f80ba1132ac6c0a90369562e01d81592b1349dc94855878f621efc3ab55858c3e4ca2ac1c6f3027213daac0c6172aff011c9cc557d8df24d32abdc175036155e620284072aef019415355758d6a1b5a1fdc3fb0eba2402ab9c7d928370944a0d5571a8760a02ab7c27304e20caa381c7e726a91bfe38186feaadb1d743c2427d807609f2a68c63b29a211a2ab5c67d0d4951ee07d947aaad31eac3dd86e2aacf23e444785cb043215f2ab2c25f082d558e04392952521558602d8033010e4ba421b409981fa03fc014408d8132023401453e7a7ce1052aafc1bb0eba0edaaacc7cd0b22172a902c58f08e2135490254a584a61374a52554d8e6a061c1be554984c2107aa2ac3df05be515297fc26102024bfca94925ea5ff098408092ff01765534aa482732576105c3d583e305f217942f79559257d557615f90e2aab7181c21d55598082) (ReplayFast.packedGroup 6 0x17142e1850aa6df144c28f8e5f265f1be49974e55841a16ea285c1410a1538fe72a937b1c7d4d362e185c7263b19ec243528f8eea075c1e34fc387ba0f5c5e64f998f9e1d6ca254f8ba8ce520a7bec27104de0b4a7b4c3eb26792dcea9b8b729ea31f8c3ab4f4da97a19127a4c5ff1e7f1d3c15d86468253088c0944f338ada573214ac05f05293ae605884a11d713cb617f8fc29e4b175c27c40d9816219bc06c4edf8cfa3b7a78ec8d910413a26275858b1d113b7e1dd82f89d471da42c04e898b0215cc2508dc69d0319f43564e798cfa1aa273ac67b091539962b68be89cc70bdc2f282aa9cc31a1c2464e5d8b7207342e04e57839a1622727c2c32ba93906058866f1c81392e33883072639392631094ec9c83128c23d4d63818603141e348738e8e54e2437c45900ce11b242cc03b075a04d4174885924ae21bc42083410b9e0a123dcc01f01d100260048e488ddb4ec421e400980120d9472740099ea200fc30382851082495c0988849114e21cc6b18e571c82574c1398ea31156213401587b90f6208c43df8e4b06da0acc004833f0bae175437686f3052e39740028431269a15c42c3847d09363994308867d0f2e38942fc86a50c9a1d5a004c273005600240038139052e39742e9861d0c4210c437c934d1cc615c4305847d0bf2126c33e8e649caf0eb49858e570a42145c7308e5d0df239ce2bf934c9ac700fc3038f512b6d34f601f955a90e7144c2998539087a397473086f3027212641a083ad1d450a4e77d82931d3221cc3038f2490e7181c01f851329450a4e77d8f691d3209f44398e44852309a4148829326b121ce439852110e61494ad68e8899f3091ca5348739dbe3a044398e73005633e41b68e7490e7181c01f802b0806100473c8873026a33e41b68f4d0f320fdc0ec820b02b63d2493a8499114a10f267cc403080a101c6b18d3d05be33e2439c607007e00ac20184011e661e641fb820b1e3a3cb4159849910e64a4273cc607007e0c0473c4f29887a22a442582849d033df4303803f1e523a0409a8f3f1f160c04adb4f3f8c0e00fc015840308021e641fb81d91f323cfa7becf7d1e723c627cfc04101d13e660ad82b32b113ce63cc8f389edf04e47b74f978c0e3e0601f82849efb0c047bcc6071ee300fcadb4f6f8de613e27b4c27d06d13d9624d866f0d3d3d4617e830b1c82566c7324f398c223cc633d86ac9dbf567c76a4e79850a126c439c849114e10f241fc34110e620fa683c3dd1a0d17662ee85ed0e4d13b62ea833e84fb09f41ae8e9884fb569c0158f310c0e18147288f691ee20d641af85d91e723d4473c8edf056600ec27682fd04fa21244138f618a3256ba792c03f1e4a4a427afc01f002203927aac011003e038a792cf2500553cc61af8e6f1de63bec29284ed005600fc15995b1252113b609984ec8103016c0d080809e4b0acc7794bab872e0e8c5d54f21a9460a0a771c5250875176620184070cfa176275fc30d05013ae62b9847c8d3b4a3c34e4eb38c3e1b443224eaf81b616649324eab810a4cd43224ea78e9e191a751ce412ba6395a74ac61f0c893a3e06d891b24c93a3692a847a90b7216c40995989c534a5413e4e0b8df24cea41ec13702b109fe41e929080573afc2028407005609fc95982cb059a3bcc77d8e29007e00cc7054e29880a101c95982cb1c523a6273ec6f90bf138a63038405080e18bc157805525660ac416692911092202cadd8e149c4308140744e1da52221244058e1983523812276c403080a13b21f0c03308764ba4042433b807e0cea13fc02b1d7e09fc1f095cb08d138461ce83a319e924ae2028407054e0034202840726de0aa2423c5e50d5920d600680ea8c87100c202840705ea570c17945a7901638121f0c2c92af109fe015827f07c218042ff8ea287c33dbc3038eb684ff09fc78a433990ee20d213fcebf00563a6419c827f0e96184438b85a707c2169c2028407007e4a4434788430fe2190c03a88470c3a0b6c1544643ab9610142038e951c42190c03286cd055e22362f286a4908f00fc94888430fe24ca22d4c6cd0d5109fe75f802b1d320ce4202840704fe144c2d4803f087622a4425929105620aa42ed85e50e461ab22d4c02b1d7e184439183e105620b0cabc8e1c87c33afcae5802b1ec2187c1f088430fe2191436686aa87c3101420392910062387435680652bd109fe75f802b1d320ce42d383e11222212c948827f007e00ec73c959b06ca3b7c17e8f508b4f0ac416082c32af238621f0cebf0056572c1f08f610c3e191475f802b1d320ce430886cd0b4e1c3c3cb87991ea21aa4ae58f61084a099c3dc84030462101420385e50cf619f41578f650b0e3b7c02a801900ca02d417e850f06a6387413f8f691e4200c442081390fd5169e30887270bda1a921f0cebf00563a6419c95cb007e4a444248847114e223421d84391256566c7718e111cfa0d7c1b28e291e4a3d547be83ad05fa16a42d383e09c23184428f85271ef23df437c8e109257187c3228ebf00560ce474c861f007e4a4442488a7087210ec40588410fda3a343668405080e24ac03282af1c63176c2f286a8925738a4718849905b624aa746c05d1c0a157c2264e33aaea218c4a04e2d8cf647c2714c611080a101c3cb87270bce0aa4157806505b538963088e118f2e1c9a347c03f0d1e)))) (q (q (ReplayFast.packedGroup 6 0x38fc2858e231cda145428b826b2b523b1a736c6210c3e3ad431d8c0d107e39b41608e710e9e1ef43d787570b9a3b0c7638239045614ecaf58c012b1a336a761c03f1e41142e606850b1ce13036310861f1d6a1d3c3de863b0f5e1d5c11c85c50456170c2e3814f034a06c44de8c0d026e04d471192ed1e4e4dec7614c0d847208ac0a781b10c3e188475a81a50f7a18ec3d787570e9e1714604855b0b8630342e693511d8e578c2c78e5504d5388e2e285c71d9a4dec7bd4e0f8b8a171c711937b1c1d3ad62e285c71e7a4dec7624e3f8b8a171c71f4e878bda177c3564e6d8b8a171c7ae4dff81760bda285c5330a15364e3f6929a908b094c99f483f86ce39c2278c58f1bfd13be09c86f3107d111e2b98d928427084c9a682132b4e111c7368f1709de17f42788e8b1d0e3ad4ac48e7b0072145c422843a9d6b569c7368671060e02bc2fe85351dae39ea745c52b265d13c62238e8b0b923a12223c4ef088e084cad38f1706ce3a5c7708eb51e3613c47524f1b807212dc3388307015e17f49428439115220542d280da9dc3569c74b8671060e02bc2fe85371d4a3b5e01c84b5250a1ddc7c148458ce20c1c05784b500723dca278c53b2b1113be7488f81088f084c78b8845088e3a4427884ef2b5a3e6a278c5c50b8e188430f8f6c89df13c430082670b86171c277866d090d13c6ad38eed10823b82277c42911fe1bcc79a44479ce23b5c33880af0426569c4228eed006e3c5c30082670b86171cad68489090e3c3c00b85e50bba21b4780861f088e12dc25a8f13273e3bf2223c4290b8a170c2e38d191a26345c278844709de4d6229bc5372b113b5e10995a71dad3bb618682ff1dd921169a68213842639c47bf95c3006e3c5c3008f051e360c3493f84a30cde02c429c8844a6a7186c9a94f9d897a57527c1c5c30b7216fc28981d9087a530406d4f8186ce3aea7bfce7106ce3a6a7b9c5c31152228c40a8f72908b170c424884510263dce48b80db0d3e07643bb85bc9edf18041404f6d9f064dec76942098412170c29c95929ecf19f417c4f638a5a142a7aec6210c3e3d4e749937b1d513cbea6084389cab170c29a95e91ca93c7e2c98c669dd7534c2624ec78b8a171c310861f1d5f3b1c9bd8f629d1315dc2ba9332953b01449c0426b8b8a171c310861f1d9e4dec7bf42139e2e09ac78f88bf1ea6084c7b6849d00723c5c2ff932f1f2a02c421385c50b86171c7448dc51b8e36e454e843d09de13c423a889f0fd623fc02a84471dd53a2699785171f29084e7a987b7042617fc744852109424cbc0648eaf1e5e3e6a744c51b1d11084e250932f01921edc11582330b863dac2b98e890b3a167c6ec8c6304261e647b98d1906ce0c347524f53a65e03247c38f891ece12cc28d8f531f1a3cbe11582330b86371c2c885931b9a3cbc62f4f53a65e3e1c7c48f670a3612cc7c08d149e5f1e641094f1fa65e032411582330b863a2c741820f1d0e15cc78f851518d93c7e7418e8b265e3a1c3db859f1d113b863008285806e0a12135c26b1ce13b662b98f6e9d5f12dc01c843d113e22a445188ab102a245c757426b9e2e144c29d85331e3e3b64057826b1dc23e547c48f6d085219d42ff8039093a10f444f88a911b20d7c79781390de613dc00588ff0a820154775c61d10da3dfa770cf170a2614ec2998f1f1db23b842e48f849dc319d47708f6b0ae63e72770c675094217fc01c843d113e22ac75c8f0e9db33b847738ee91dd617fc01c85732b62227c46c8f6f06be3b6278fc5330a76144c78f8f531eba3dac7b38f6d0ae619bc7ceceb9117a236c7b7835f1e453d7678b8f9d1eba0d9c75a4f5d884627dc1868f5c9f3b108c4fb88a3122e22a440a889f115612d401c8f170bfa3abc7824f81861a0d9c7564eaf816219bc75c847d1d5e0c341b38eb09d5f02c47574f539e2e3e347ce8f9b1ee612742b985ff007210f444f88d91ede3cd61af8f349e3f14cc29d85131e2e3c7c1b38ea51d6a3ac475685ff007254dc2b9889f11b23dbc1af8e9c9e3f184478b95f10a2614ec2998f1f0192171411582330b86084c7c08f6b1ece3db47a9857303c631cc38e95ae9f0300dc30095b69ebb18047c04f1f806e180418495f31ea63d747ad8f590ae654dc44f88d91ede0d7c78f55f38c2257c63cc8e80abdf170c2e392d882b720840ad44f58fda236427b84f50baa11c422455ed8b861e5c2df55eb8ada17142b18dee9cab56a411582330b8622fc72a55e98f3616e2aeac05f0c4e112a6f4c56d1bd11fce46d87f2a4e749cc23e55d38a5e4cba423c5db108d512e2e1944aab9b056493a88a5086d570e3cb85c30a7216e2adac613273d56c624e843cab5f170c2b08c749f0350ec7c055ad8b8a170c2e38489090e007c2f68510ab4f170c2e3848f818a1a1c24755938f3616f2ac4c5c30b8e1224243800f0bba4e62ac2c4d509b62fba5fccbe709c22fe2ab1c4c72a731e8c2e55537896610f2a53c2a10bf12dce5b985930b4a303aa39c0fb28e5520ea4185ca82ab4c140aa52a58fb64a946c8c0fb0d6e36425a8c20701cd20462e285c710222d1c26a8b50902317142e384dd09c636ea403c811100d4f563ec86b304a2137c9ea8414a9471f5c27392f529074ef436c53d5a7aa225aa33d4490f05516eae2808a9cbf144c28b850b1cbd512e3cb85b88a17) (q (ReplayFast.packedGroup 6 0x73410756c981520b6a087c10f047d5b1e1248b02ad8b029409556a58aae5a942a856c3817e0bdaa48c56d19d920cea19949128f907a63ad81bd0f0620cc0f44837a8aa06ec4428836ad83003400b825901d15afe14682d2ad7b15b466556bb88e21d6ca74956712755ae632c86e4a72b50249ca56b78ada2e6a9fdc5b527f52cae2b68af09057135459541ab905606aab5ac3bb05e9351e26e84e31a8d5ace1a1927cad6306641c856af87de51daafdc4e32bf55a3e052968ea5974b2c9e956ad80ea0b529b4d3690b955aae27384db16415aa62b18ce0852b22cc14a56a787460e546be56a58326143ab51c29905a55a862b68b8cad3f0d0c7b4569d845a0e42b4dc1832bd51fbe40287eea7a709241e993d2a5531f6c9549604ad331824b4bc61308d95a5630f95d89bdb158c6f65693807e10f2b1dc05d2c763a52b48c5690ada34a2b47c1032715516e018945aad1b051c11f5221a442413c822849b208d5a2e0cc838eaae300fc9485247807e55c208cd24702310a563138294ad13095c07356878ada593249cc24707ba24e2b42c8e5112555c6ab89600ac4f589c5d25683a65e30dab40c5671a6959fe5bd856d191d4ea62d29457275254ea6fdcc110ac637eab3ecb1709b62c4ab3dc28905b5598eb318cd0acf301b41564ca5971a32ec1ca8ca4acef4cfc05d83e901d1592605c9648aceb02f40725673acae37cab38cb8d19d2159466f5101971a15a466c5009808259127fdcffb220212a4804566f9b921a546e6566d89fe00a2b35cddb0ac23742b34d657182215a46f94da59b3a13546d2566797c615a46d6566583ae0f22b31c4d51991598603882aaacbf4ba4045565d809a03a2b2dc6950d2e3332b2cc05b2c612d4e5a984d51691595e2b6856717fd59563d687bb0ead594e0c69298aca31cbc0c19332ab7b0034ade564f8ac22e82b26cba70ac634bab25c20501cd59260f980e09167213c459929aac8f128c2625645817207cc0745643872e2e52b20c39d074a31f2b1fd2bb04b6039ab1ec235024d58ee99a8084ac73098495d56378416039ab1ac299071d58c60199630ac6713746905631810a58be9748936ac5b072c1e2562b99221a4c641562982020ca2b13c56d1a69589619286caac470404b10c259025d3fee25384af1ff5587e05d80e4ac3b347c67f83d11a11586e1e3952103a603a2b0cc04101c9585e12c820cac2b3234664869919d5584e67583db197558467a68438a50b19bc942560f81820bda58ecaff163a0f5c5935241845e4902277c42909dd036624a80d8aa3f1ed4a8f549b84ea526a942c6032509002613e80089d8717fc761408185720202906c5912419394e01d8e529c671ad4719468f8bfe1a3ab06d541235554ee3e5953aa943137ca50549d89ca52729e1c3d52785507e128941eab6318a4ad854f384a653ca794c6071e5149e62c992789d7f00dc75f560b80764a427a4c6211e913ace2fe8eb29ecb180c7b255c187fe5702a3ec0fb28f950ce0e29432ac130944a2c53df87be4f7aa11c25328454f1612593c4ac03181cb0055f9860e57e2b03c7e7257556b60ca95aca7d70f649f54f278a263c9a724c2bd1c91557e1eb955ea8bb091ca2e54578492515a4fbc42313ed26562118994ac0b1f6c2074f4b808a3d2ab01c14f107d55f6299957ca47b040c987441b8fc2106a768c5c324793b2e7658ed0ac0300fc21c55ff844608bc09655fd809a4f3aafdc4dd198157e6057867105cd57de2bf848cabeb50f417954e18e8e5382af8c6290c561f12ae3c5b32b8d57ae397837aabd302ec05b925eaba7172ca7284c6ab8f13ecadbc1cd0b09543612b950cab6319dc30485f8ab5f01ac11f55ad853e0e3aaaec2c52ab9130e07884dd0985564e12c80ff047d3c9609a8f249e970b3c9724e5180560adc1598f4a80130024728558d80560ad470a49b38b8e040c11f49b1936226cc2fc4ad18ac62b42ac4c687018a16d424655378d8217e2a79c0ef09ce53cc97a520f8fb6483aa69c6950f961b5aa60c0f109be1acc26353598df61c9a794c03f1e514cfe05d82f8a65f1f949aa52ed8d66528a793c5191e4d49e60de8f349f2b09240f44f9184a61374aac4f35849207aa6fcc4bd1b7d379e79a95d31bf2379c72a8f949bcf37e47608de71e6a150472a823d04563e4409688109bf33b046f38f35045608cc2c58df90a8222fc1078dcf98e617142e185a30b26373a639c5c50b8631842c78c729bf33cd4ae992789bcf3cd4ae98ec10c7656a46f38df924f317247c74f898b222fca6fcd5d32b5222fc6f395ef0b8a08ac11985c30a8217247c285731b9e168c24f85a118e63e4c6fc87990421379eaf78f951f1215043e087af0b8a171c7c884bd1b7613843748de69f07236427b4f7f8a82560a7b9c20529953db62b08cd69ec317142e18f5d8df214427a9c3cb04193cd676084450c76118a792c03b24f24a42721c3011c853b3e66784db19b13ae62b98f251d713b2e76084450c76118c72a8ecf0b923b2a793d32f0a4a3daa790c5c50b8e3d4a757c5c50b8e3aba78dc5130c2e485a770c2c30c02571c0038dea9daf18042928ec29d833c042e385c526f63b02766c20528393b1e02280ea9d8b04dc7b04e6da4be0aba71fc8051045388e01d8158981b228c48b869a8a17081c2dd426b8c3e188431d8c0d0426) (ReplayFast.packedGroup 6 0x1c3c9928431085e10b421596f12b3a04a4b1e85890b761e7c1ac979b071a2942282d6d10d921b0c3da812b296a3114232952523e2162499285052ec95ade14596d12f16595e3909788a4234844bd4550ba1c644fc18091aaa29f12542539180a26f44d418090d89a9f436c18091368517029c38b971d05160fd43918259229e5cd4a8587ad0f6a1e7c95c96390f861f0409594b52e22037c06e82072b524b64ac996912f5a36946a797af2cae5c2cb5b8697060a5da489856b7a31645b48cd84912ed14846908914105fa4392909d133060e45f2365c30324264502145c7ad2e2204acb1c971d0f6a1eeca9286cb05161e7cba583592e990a2e3cd96fd2d6e1c8cad4973d08ca18c414596912f5a5e94bd7d173212a3f248b7917d092a068c2928be8af5b468c8ba830522755e96bd28da4af5344cc8be830121ad5e9662683d909c25e92365c6cb02565e84bd4574b8f6a1eb4ba557ab9c222e62bd4c7210e1e54dabd3c5931b8d5e3e0dd8cf8ae1309bc1438028ad6f1ed43d683eb251e1e7c39185ba9ad30e746b456439c22590c5d34b77a09e125c8e54b6996d22ddab33d6b71a3953f6443886728e5453eb84835f29f943eeb33856d2f1d416e82d914f05fe43eabd2cc5f0ad22dbabd1c3cf07b233fa681c3d31afd31366818c35079a31325b4c3a316d15e86009802101d1365e16f947294a329446cb579f8c121aa2bcec7d90829491e3039246aed30e5c1d18bbe94a35da41d18a50af373f1c8af90d522c2181c02e922b07c15e663ec86d6ae3b5e5436e8723014e5c72bcbc70f26c54ef69de86d4af2b19dc39086a8af2704fc0bf5791952215b44d2578f8ace2f6a0f3c24303cd1b4e3ec86d2af1b068c8524def9bde158c60057538fb21b4c9e393e89a070f641e78d02ae8b15b42b39744a94f5bfc0cc968b2db6529ab89d3652e264cf2b92c1ad2ea65c92bc5c42d085611a2622c42d085611925bbcc45072a2ddabc4c70f2649222ea2b888b28a55a9ea7785beaa3b0744b5354e7aa3a53fa6cbd4e71379313e6cb83d107ba313a6cbcc79079e365abc3c49d238d5e16054846aaf0716842e5578181520b62bbfc22d046a031c91f53cb829e06ca98dc0a905a147d612993ca994f4c6c8fa8ca7096e12cc8fb53cb819e168c9e5577d89ba2f9abbdc05f052d2c0e0bd821496032c0458183d7166524464148910aef31a2c49e4b0187a20f745804bb387462ecabbbc56d12a55db648e877e967b5db459e54e5a9ca172a08cc1190b955dd691f81b4aee7113ca7057718296143aba0c3432e820f126cec4e709c636727bad7711eea0e8c1ce8b2caee32cfc57c839516615dbe3e695d2aedb138459b55c5ab8a021ab7bc7bb2dee54da6aec5631ab93cce0ce8f3296d32db41cb8b68aed72f341cb8bbaaed329441cb89a0a9cf2a4c1ca8a5e88231f5420846cb885a1b2a278d4e71bbe539c278574d871a5d341685767828205fa6fdcdfb0ada158460357658c621162bb1c69324195a9eb5385888d9710bc365976182061332b53c5870a061702039c0ff00e52f865e3839717c135b6b538d6caebf13fc2aa575d84aa09241278b6caeb756b4aa7563d844a58f2bacd31f05b1552eace954aae230894b884da59b4a136c2708d98aeaf180cb1846cb8bd21b2aba6c7c30f6a1f043d6974caeab19fc24557538f861f04afdc0b9016e08fa589d5fb1626135458857518d020bdaba7c5a319850306060823eae9b4d141575721a47e5c84014574b86c61e7aba4c25702da4d3c108809d0126071c0e4802904de09d41b441ed83da03a2051c0a32e8f4e2c11a9298ae8b15845fe54b5844652d2ba1c3431ed25d06116838cacdb10c4b36573f94f6135453f573d809203a400f817eae7708bc1e4566584e609d4544966514c55c3e112970eae7306041c8573781fa03a2b9ac68105e95cce35f96f8a413135c2389208ae63012c931572f8b464a7ab95c3e92e555cb61aa82daae570d2cb1645018b661402528c9a7073a2942b71c2992dc553ae139827104ea53aa363c6c30d8e1eec21894cf264a09c41c85729868e5c5ab93c0a92dd15c960b880e8ae471e5c356572182c206b2b8fc27104de0b42b8ec12b297211b2b8dc4d528f95c6696d80eb008a04aab84c1cb2e115c5e1c6838b032a0aaab07c3c32c1e0f12b8ac6670d5a1b92b89c1d305ed5c4611a812eae1f08d4096570d8b46346ab6fc22308395a46b6f9691174d5c2e3e187b50f821eb43dd96ff071e553c9a286cb8bde1b2a277c26d09dd5c263da83e92a425bf41065707889e1542b82c6770d4d5c0e0e583e906860f12b80c0a705b15bfe138827507155bf63408dfeadf718a433556f98cee1aa2b7bc44f2d9d54de3629536adeb158469656f386960f1285fcc3507ba34da85cd0bf0a2e42e2b78c015004603a2280c5012b6d5b8eb71838aaddf0fa41e256ed83963da2b73c2992dcd5bae024817eadd305d40d956e7868e0e2ab72d4e509815676218842d0aa13846708959cadc70d1c1a19325004650f2a67c27508621c142fc4931a99e0a6449856e187e21062b6fc5672d222e7ab6ec997133217e2515ca29145617e2b6dc34707195b661a39420adaf158c69656d5869e0f1227ed6cf09fa117c2aa8225025d5b4e643856916f55b4613982712c515b3e27e8550ad9b17e427e927aad97))) (q (ReplayFast.packedGroup 6 0x1b5a9f3c25127cd606e12880f10fb21acc26f93b2b0331cecc0bc44f25d608d426858158cc63d42c09c25100fe4f9e9f3811eb023113c235580f8ed21d943d987150e265a9422a92c0b01b113ca8d580b87e64bcac04c0210919501e35e87df04b2501a045c73b0aad02260458001011154861f49520a0c34184b26d64d05820aec862415f82d6057c2038109047e0724a225807aade00a40848065065d60161388330b0070944be74f5d9eba14f2c00c2511001568e1ff86b72b460c8293bc18d0359054e01d929124ee054a284c6f90a115ff68c1919f0a4e426a9fed3fd024122362ed888ca0c345ac83090d4afef48748ba57d98f6a1ea4373465ba8e651ec46788688ca3194432d92c0af37379c78b54178fb2505c207572b8cca05763f186e882af181c28f81372b15000e0ae800302ad520e3eb82492905306e1e88c1aae53077c0f190949957307465f83d719555b9e19297ecadc30bfc89f4ee3805e3b8a040c02f0101544612a9510ac4b1a04b1256db840e5e6ab6cc7e12dc15b3e3a096daad371d04b73568b873a5a6ab43c73f2d9d50b635b942c9d7f181475f56778e825b62280c76d0a0159863b7972aa7f71da49fd56578e8e5a2ab27c6392cc1534636894d0a7e7137c9f94d9fafb2595cb278d9eacaf0e4c1d08d74ac9f0e6c6b3564da2420acc871535d8f320da2830c2b722293fe61cf83a1180125162578495208d1b1eb2696872c9d028e051965701361c84bfb46318e465a42051c7bb2cae1c5c0519527014a3fe449f96ff128a02443e187c120c21eec39086312d1649f493d81992f6a0d1c36350618c521c84b7d935d0d7e5ca2318c7bb2dfe118c390863110de1b24b9495369ff33fe4b2b809b01464184bff96772d715fe6bfc8ddaad7345b48af902d21aa180cbfe943b24fd4186b2b8ff90136028c8b6916522be129c83090d52cef1c840755061ac0222a44258f9706020c2c898915d0d0259da80ed061203a129c257849520bd416eb5c980120b6367ac00c3a1074a2f5abffd7ff3002129c2579044b003412425a91c0afff473c8e284a9209d5ff621c960100723fdabfdc495237d5e567c595349ff3595c38b809b014a549c05187bb15a25e5435f86dd0d465fb4391879727323fe449f89452dfe3ef27fcd16522d23fe4252915e9ff345ac86a91151ff2457abfcc56d17dd3c7e25984a52091375e78f8dd6a0b70e7c5f84ad1808a4ce24ddd05b15a226ea82dc56d0ac226c27dacfb520b55fde3919398a45f12942499180a45b48b4865922f05fe40f2bfac2b722455fce5cf85631a492e862ad856917415fc62fc96dd0ac62882bd1cd1309b6346a42ac85511293fe615b827e9f6b3fe47da51f79a125e8c615501da03a125c25491f6a03b419c24890729ff30c3c182830b1fe13ed67da8ff9060240727dac30d1f695fbe15b8ec2afdb0194bda57eb845a16128a5c2ff22955fa66c9889e84ff181c01f827eafcf2e042b48cb6afcb40ec15b900ca78f4f1c8bd5663acc65f4627097d0afc3437c8d082b722394f1e86b82b7222d4efebf097d28c6718cc1544deda78e5e72603cded17fe156c6034ded8ad237b264dc7d7277e1b5a60ccc9b079e3062b54d6a9171e15845c456a98ada5aa2be6d7cd2f3958963199624afc73f1c8b582bd22295f8686483071fed504ebf0830128255f868008307219d5f7e02e9296afbb34241c98cf6993f2e0c6598395193d5f6e6408c8f072e31f2beccccb19660e5c64f57d799022dec1d18c8eafab183cb7d57d3a1e6413c17f9148a19748b4180922e9f6b0c1c18790ca9f473e8c183830d1f695f4626d8cc0a78f4f1c36957cfa7d25f369e39798abcb02d4af257cb856a0212be4cc4d1a19595eb2b812aaf83184cb7c57b99b92136c6dc5789998a158c5c157259326158c4fe56b99706332c1d18cb2acaf5ee4be086e50cc6028cb5c92db2e22549c08887bb2cae5e241c7893f28c65c92be3c3a1073633d2be2c2bf1f7d5f0e180912eaf835ee4be0872329715f0636e846caf7f04dc28f9350af7b3e5ca1d9600af731ed43d697952f7a5ee4ad4879eaf7b1c8405187172df611b2bddd2112d215ee639097952cae028c96d81110f760fc438b835906ca0e2c0d9893f2f115ede15c90c4acaf028c319965704b204bc0809394acaf09c4b7895252cae5ed631982aaaf671884bd8c2b72bb15ebe4068082ae170ad4b8557ad894e5d5abd4c301211d5e6e024852d2ecd4e969d28fd32f363eda9d2d7a9274a4312bd4c2c3056a4482bd2cfd305823eda3dcc0110f715e6e16182b71f7d5e5e45b847aaf1f3f547db83011f815c9612e9724af1345b488a8fc721aa5ade15a96b6aee33efc7db82b31f8d5d468d1830122755d361619296ae9744fc8bd82fd21c55c7605c80e89f7b1c84bcb4fa5879e5e3a7d1cfa506023e8a7d6c39717813cb67d68f2d1f795c2e02d9296ad6f016cb5b56e3864a5d42b5bc605252f00c494b9290acbf24dc019965e8e0b1c14bb846618c0a4a42145c79b06d1028e051971d2a01028e051828a8a0b437c18690348517029c38b828b02025b44b8e87c30f6a1f043d687bb0a0a09641fa81270f3e1c84b2b81f5003a009cace823f2dc6066a282c7232d6e1984145971d2e164d4cba585050b755c2eb5b866105165b443d696392e3a0ac408887b50f76) (q (ReplayFast.packedGroup 6 0x156c67056bdad7a2e0aca1c2f705e61a141e25941886a18847a6593f895200e421c5011895e4042c9ec73d072164eec4580aab2731f8cc4f551daa3a16fac98c67d32615b3621684552d994d669ac83689057351c4155937abd20392c9ac7df0dd12f6e8249534961f57a40744b0d961e0e5c586421f843e2f6ac99c7ab0f761ba2c98cf6705ea02fc197592f89062142c96d5e9300d0cee303833ab257593c83c93b724fa4deac94d30500055d9635e9764b24f1cec3ab592582020cbac91c10330d9648639d8554b23f09242c985cab23b1a5c27085a31935646e471821d0af5646633e933ea72f1f8c3319396aac713740789562b22f0ff43978902b22b1394aba5913831a59e2497c92f00051b2e1e586cb2655250e4a190e5061240f2b58c7472d61216e42d8e4ab223113cc35590f86ba49f2c86c6211e7d56ee02d95ba89e7017421487ed0fd613ccac858bfb17e4deaaddc2b92b7564162959904a66b4cd4323590b8c3203aac84c3172bf1641e15692b300d2497a2d3c5a71091641637c99038afe143ab45c299065d05ce11a8227013e05cc0d753fd8e7a5032985c25107b203349fe433983060ce4b454857860a1a7c42b930ab20306ec1eb81eaa70b1f949c2584585e6041cc2258ff842256a410658fd8162078c25080dab1f715fcabe547f8b8a51fac7cc667271963de2d09400b1eb137cbe758f38c221aa2c78c53531df185c9cc58ed893a10dac75d13122a20eb48ae57638d2e5e62174c2590421086e6b68c108243010c174411b8236086c090483987fa060c41c558589c25d8a5fcd58517f163a611683c499f31f3c0de859919f163962c7847124a54eee12880f127765302a54c741068e0e42929c5cb295215f25b8c49b24a5087e10f955101ce63945798b71173e033481a58e5843e639457958e78fce1062b79c76f2de547d627191f4b1cb138c5f4421f843e549c6014bd18fc209841f3841c843f2e7cc718bff0d2a55445b883df0f96098497f8bb5082e1ad41f185a5043e2f42c71c7e72c7118ce31992b30dd14ef627393bd25e9030617980bf018163861d0939cb1bf0a3c07786b5128250dc08f58dd85660ad47e357c5af8a4452c6dc73d0ead50e6122943881b3181406c58d994f629e401449ab935626a40145067895a12ac833584f8272613ac6bc7bb2fda0e3ac6ac67b0919634e33286e49c77195432f85f88013002471d57878be2178c3565049a37e41148248491208d46febc391c1092e46fabc3c4a92f0d42062539080b1a30c3c7fb4d8f9b1e347c1e88cfe9b1f0f6c1e68d8eaf5747e4bd558cf84e648b450a5109895212d488458858c12632c35240d9806e0c3406c55338d2e1a646fa4e01aa6634d434c8e008abf6334c428dd30abe2fc2c42c55d310963365f48dc50aca372ac65c5e50bba19aabcbc4bd2f2d63262f485e10cd5631e2f585e30cd563162f885e30d49630e2f785e10d4963066848d1d07462e6ac02c273300962fe93d9078b17b5384b279656b17719947a8568d880a0644b4698b98e7a0e32c5bc345071162d6a4c820cb16702a40d9469d8c0a1a7475f56438c4219128fcc4092c85420621991f90952129484050b9a172149428c91feb1630e4c1479114b15f19c434f5729ae523fa40f0902eb15b317c2d28dccb15718841b682bb0c8e241c4268131052e001c19f58a9809e4b9271fce3f010d629e2a09590af2f1244bcb96009c43012471058a589c2611aa0bc7cf0d2a608ca0b5085807e00f484258a3844a4aeac50c73b0aa11c2638c87090bf1627e9b186e8b13b0d940d8550384c2540ac4dc35924f9626637c852f0e4d075637a855483a307540e8585580826152c4bc73b0fca1d5ac4ac18f2685624e3cc86acb1230d741e2588f8eda618c2c3588da4fa1c1493d588b84c2105a208c78328921042c44c76d0bf211fc2c35887844e581ac42c56b17d5620e30886acb103075c3ba83c4a5d71cec975587f88c655fc235587d8bc617d4393587b8c161c9ac31c42f0c22618ac3cd8330df21bd411b8554b0ef113c98758758d165402c0bc7ad0f56605ac39c45b099961c6028939883a30744014448589f65a1ca9885530f661d0c11686af0bf212142c4586f8aa6154411a87bb09a16026c0485f8a4ff1da42c440d981b249faa15c1d728551db63b687710bf161b635e8850b0d7040c268586981861232c33c013004a05fac32c62b0e7e17e2c31c67b0bf1618631d846a91ab2354457585f91a622e2c2ec7e30dc1616e227923cb0b3081ca0e585780ce118a739c52d1ce5615605e8028b0a702dc05e8850b0a30b04b0542e9828200a2059d25701660ba40df87eab09f1bcc19f584d8fc21062c25c66f08f961262d283dd2845611e3eb85caa55309549545845ae6a48944285843880a1cf43e2437d8e521eec1be828d065d39860628e60b083004c01080e4a4334864157583f8e86155ac1ed83d0655041600b8105055a49a2380c7010dfa1f122acc73f0f8a1c042ac583d820a0be2c1dc069307318bc1565233a4660ee2a29c7c90eba514cc1bd2330f0560d646a88a2b0671bdc37a87c4b06309141ef80cd03d560be128982d87b62002c15c16502ee0422c14c251079a20029dac0fb2769609e35b828f1281609639c87370bf1608e3d28780b0431f949d1581f8e0e4dfac0ec6b309be) (ReplayFast.packedGroup 6 0x49c15683e92879049e01185ef024e0fa417c47e1885610bc6538a7a824f046497f8a1302024f7419487e104b217842f7820b024e0b24916879d0d4d1f8608c92ff085e10c49f187b51cae2a2c9ee8a8f142617842f780a3152e1a9c34a929e823304643f0895f118d24c6070922c918f231cb6c89310b16285caa889eb13c615b44f387e5138e106250bd6d91262162caa8899113d6278c12f8417138f0f2c9d589c692e31f444b848c7804617bc35f98e72c0e0f8c11388c692e303c426f86b30c7e4eca4afc1190fc2257c4b849858ada158c55c999715612606334978a92eb097c0c6996b071925c6498897112ea033c50b4975b336286ca7b8a2e92e324c4ccd897126f203340ec8023002a0384122858b0bde25d455e83df0f9a40bc1f182f914d65de49164975819a17842f7842b085e40cc81894f7155a1ab424d903c92e325c43f385e10bde199c9e04971926203340ec8023002a0384ccd85e10bde1a9c4b8903d0d2a4c9a4b8c0cd156e53dc571496983b216fa4afd6d9023120be417927892af15844c44931926226143f380230bde2a6c498898512a70f8cc73493192a6255c124999b12ea162c3eb84db0b9623cc416893113121f944af897112d226041e58418930310c4217942b130206f42c58f3492e3162c4b850538d2a55b2498c95f126225a43eb858b12a6255c124999b12ea136c2e588f3105a25c64b893d292631f5c2c5895312ae0924ccd897509b6172c47c86b320a648e44ad8931322e259291cc63f2905414e218842f285626043ad905313193cd679a897181aa25c2829c41b2eed254ec1090528fc304643f09053265e254c2b4871d12f1414e4c4856112fa6654bbb47e182321f8491c9052a64f1a5c556529fa33646942b991a8a47310ac218907382f614f2838c6952fa5414e12d92fd083e17cc2f087268fc30464011801501c61f82751c7a908392b762c98adc954f008c2f787b50ed6231e17c925e8fc3231c2f085ef13aa1aa43f08aa707ce639a553c0230bde2a6e17c93b9044e4aea4efc42f08623a8a4eac5e10bde1ab2463c42b085e329c46389d5085610bc653999b15364de450b8943019a53dc81783f11559231e215842f118e277c2f085ef2db21ab24efcca7154e1f9cc7c48c7918e1b342f085ef0d5210ac2178ca72db22ab2463c6cd333617842f7842b085e1ddc3538ca7142e2a6c4ea80f109be1acc99348c38b4a16444ef47698b4a16744ec411982321afc9f9411992da666c53f8a7b09b217cc2f0842f0862094c838858b11862a2ca158a6502322a5c3e685cb11e620b43b4877f13a216cc393477f819e64023b4d3f30cc64fccccd8a7f20e2162c4b68a7b09b2094c08c8a970f9a172c479891d086210bc4618a8b285629943f187690d164e323b4c75d0efd0466218842f11862a2ca158a650b8641c42c5896d04a6666c53f8a7b09b24fcc07884070fbe3b443b485b113a21f142c48a83019e06ec111822d118e2a4c3e98119253e01d40a78151035e269a463c73b0ab62a1a461d0710b1625b4129999b14fe29ec26c80f108e2414c34588c3335a12e2461c8c3118e232447b95390989414eccd8a7f14f611c4838858b12da094c26c93f301e210bccd599af0b9623c447988f71192238c462881b098a50cc50992390f4a29940688a97256e41cc4e899a907da414acd7c7c70fa64e343318a92b357008c00a80e4a0e325b453d93f300460054072999b14fe136421799ab1516163c2389071335b034450959ab885e10c4a15998d29b6160453289d1045e1da49dc8a9705ba222acd4c30f2949669e2a98a86a7e729ec4b6999b14fe2a3c26f842b085e1f5c9f9868b20d966961eb956cb347009c00e8023002a668623898d8b3371b24ccd599f94ca1d6ccced42b1515666e216842f021a134acccc22d044a0842ccbc73b2b39665621684313327063c2a9599185be50dacc7c6bd099566360e694dab31366244ec5437a94a50dca395989b31208bc0e68ac1085a10bc2668aaf240a2a7acc5c56d0ac6662c563873b157d662e2b1959d157d6626cc389af29b617cc2169989158e158c55f873b2d496626cc3856d135d492e086924ab30f095c0b68210b30b0d0cc5c59838e7a0e34112841eb303071c0b28210b2ff096c1f78210b2fb13843498c9ab2f741e4a6c56cb84ae5b2a63ccc79074a2de2cbcc18f03615a9eb5385c0b2ef1844cb45835b06a13a2cbac343072165ce3ef8846aaf709242c99368a1fb0f44ab64c6d8b1e168c2cd8c6ca0bf063cabd4fffa0be3ffc01c90fca0bf00dc01f905eb24316842cd8cdc9cfb10b422a8e7d324165c633b86790f8965beb508ce8b26b1674666410fabf6043aa4bc5a119952c7635f993496130c8ca4b8f6696032c0458e8b4107b22c22cb6d4d526f565ae3d592bab2d34c942fc867d24bd659e33d861130c61c34356595f8ace657acb2d49904b208fc09680dd2485658e3ee8756b2c319dc33e93e2b2bf2e1ccaec56d19b558ceb198b22b2b7129c24a90fcb2a75364baa9952b2b30bbc36193e2b2af13746685955ad62052c93d51c78936471aca9c6eb06556546292833ab29f1be4287592f820e64baca6c7070e2617e2ca5c1610361636e3f298dab29315b4674415f84ae057c0d85947844e06c20a4c149039e5354c5f5945984a15b45b24ce18ace))))) (q (q (q (ReplayFast.packedGroup 6 0x33ca794543885610b423284630cd24d2a1bdc57103b20a54528858b06f616fa1bfc42d085e10c48ed854123c10dee0de824906fe223c1bd871515510dee12481bd09aa0dec0d388e5270a150c569437b89aa11c412481bd0fb6172c47888e306f6232446548e58232069c9c28a48919715f42bc87a50a821302447c5f3004e00742f080230bde17a400a89b1135611c426a8543133a04643ed85cb24a623c43d288c911c613042a085788a8711c41ff947d0d6e03ec4658eeb11ca150c2bc437f8ac60dee38a8ad2852b29442c5842d085e10c4439959d0aa6665ccca87290f561ecc3dd8181045a089411a858909a6277c3bf837b10f20a5456c8ab9111e279c554847109aa0dfa447d997085a10c42a98235085e56743dd84d3157208b43d9858915b266544de872903021dfc1bd887911f221de2b4824f331616dc5548ae709aa556214aca51085a10c4cca8553044a08b42b68567135e0a54a968990852b162c0ec82948eff10b42189995332e21cc4d0856d14bd0dfe47c888f0efd0a562b6842d0862154c11a842f2b3a1eec269822d0f6616240c08729332a665c439853f004e00740118015136a26844de89ad132226ac26a8249037a1f4c23885cb31ca23d447887a510ee2324af5837f28fa13041cd829494f729bca158aca8f071d6c3e7878294d7158c4da4a65857e0cea528ca5106ca0d64215915514ca4214848842f026e29ac8738ff521d23b1498298ec94d7181c9a881a522a12996218915894a310c452885170a4a0d941ac90a294a310ac218836506b2428428c91b08ddb00fc30384990dda3b6251bc6072ae128be39e838a9437213446348b7897a64fc45b8e40942f072c1e049df883a29423b4cac113be66343b48ac8942705d429e49eba65e069a4f1c11905ed274605193e2938f1f9420c49a785960ab24b6c34307160e243d998e892bf1cf4c5d49218c0e0a0246fd62f010d231e313977a91870d8c1b382148fff1a2c86545f78b1e20ca0d3c5f7004e007401180150fc2069cc6c47e1885a10bcbb041a78fc22a2c0d38a9711be08b44ef85b1150610b4218855b334d1f86b9f8a7f034e2a5c08c8a37004617bc2c7847128fa20cc46588c914ca2394478877f13a20bdca46477fa56e1e84c8f45f7834e2a5c3f089df15161dfc06481190bee2a3c51b896d004e0074011801529e6163cc6c47e18efe03242fb8a8f12da046451b858b29e51dfe2fb8a8f12da046451b877f0b1653cc4b681a7152e10c43ff8a8b1da21f823ffc96d118615c408c8a370bee2a3c4b6858b25ea23c4967930105ba069c54b8a7b0b761ffca468a649187069c54b85b70fc329ec06789d08eff17dc54781a7152e277c3f08a8b0d16231c2c6877f15061c5454945f7804e0074011801531b2230c2fb48df885e10c493f48c392da230c1298119146e10bc2188a1301a25164a1b881705be2324532947d3339230e27384dd151e17de2d48a7e834f069c53d86991425069e0d38a8f085610b43bf8a930b2b198c23144f582da08320d3c6cd0eee29ecc6184f51426257c2c588c70b2a17dc4e88259023228dc35a87cd1186493c9e1997d12422994127891d0396269c0d3878502de3d4a27ac7770d9a630c53d895f0b16046451b86b50bee2744215842d085e10c4103997d213e464c8cd91a5049e1dfc85c93230a8204dc27a88de92bf1b342fb89d10eee66345458591318646a22cac42d085e136c2ca48c7823228dc35a896d04a6139c64d41a7950617dc4e8842b085e10c485c820702da48840d389a6918710bc218875d333d1dfe2b0856d150e66544d345f78eee17dcc61842d085e663c46145f7885a1dfc46185f7247a2a3a461c2490f9a29ec2d68119146e10bc2188a7f2e7e172c47888f3119220b448e947d28f62a2ca158a653202128ccd2477f84921f3453d85ad03b21ddc011842b002a10bc218896d01c6138c65385cb0b7e23cca15882d0efe29922fbca7b023228dc216842f293a5d844b645a9885a10bccc74595aec229fa093c8c315ba27aa08cc11925fe046401185ef085e10c42ca8a8b2856049c54782f927b91656ccd8a7f085e29ecb9f84712329049e09385e10bde16a2093c127004610ac00a842f14f603a480e4127b336046497f8a7f0202178401185ef085e10c450981270bee2a5c2ca86bf27ba5a2c17c8a7b0d5a4de4b9f942b0d32257c2d087cd15160f2cb5d459582324bfc50985f7152e2a3c34a999b14fe17842f786a7085e10c42ca942b151629ec238919a8b2b284c54b8a8f0f961acc53283d514f6135ca69859512422a2c48e998d0b16414a2fbc5e10bde17dc354811902022a9c09380230bde231a2fbc11902022a9c09380230bde17dc463d3dd2e060be22fbd99b02324bfc53f8a7b1426231c5474127823217842f7812726e617dcb8a8119024e4dcc2fb82590fbe510a093c11925fe284cccd8a7f0bc217bc547812714f61aa4463c697085e4fec4e3412782324bfc54781270bc217bc54b86a702324bfcccd8a7f14261a542178431118e0f54532942b138f2a2c9048a7a918f046497f999b14fe008c2f7842f0862478c4e382f927c61ed472b88c6938f666c08c92ff14fe009c00e8023002a10bc218942b33422a2a4afca13004617bc21784312422466c17c942b118f668c54541278232040400e80230bd2) (ReplayFast.packedGroup 6 0x4b6a089c0f50bc22b243bf92da81eb17cc2f085ef0bd204e41be887701ea15842b689b10226276c1bf877712d20f74ab281a6822703d42b0874b10ee0df409c837a81eb21dc1be813901ea23745698563137a5c9c0ba8a0706ba06cc052898908f2044c54d89e688f3094c03a81a711ca639c4ba8adf151e297a089c8dd10ee2b4c2b189bd06fa05d40d980a51312094c3918ae70272162c1ee8a8727b611e408989a091bb1c741be4877ab3a1ecc2178431085a154c1168589027208941be952d0e4616fa1bec37d0fe62b24cca887710f3662c4d747f38ab61584563437db32e0df43e4c5f30bc217bc2f48a3f157e15a44d8477f815226021bec0f506ce03d4c59937882730d8c07ac0f506fa04e43cb89d5027115e61e583dd270a069a210c7d90db10df654180f4852b2ab454f4139885610b4218829502720df4251842120c50a562168431052a29fc24e907d0a8241aa210c54120b90df6215842d085e10c45454139896a126c09c4295885610b421891ff0a8247ba09cc42d085e10c4834854120dd03d63e49997332a03d4013801d004600544d5856d155103e6cca999710ed03d614a87c906fa0764216959d0f7610bc2188553046a134c11687b30b121dfc1fe8181332a665c2c58421085616ec28987f3048615b456c8ab909aa11c47ff80f511ce238c46688f128f6172c52487db023103d60de826d256e15e43d281392b063bac46e80f501f2002a3f9c26d084210ac21789bd136a26b43e98249037a1354238991f1ffe23c447187fb0af203d407c81390fe6560a1bed995332e0df443bc5690ace26f21bec42d2b3a1eec21784310aa608d4269822d0f6616243bf83fd03021ca4cca99970b1621dc4c889af137a26d44d687d30b6e135423889c10eb6559c43c89030d6e267408c839706f921de199856d085a56743dd842f0862154c11a84d3045a1ecc2c499970b16279c56c8ab910ee23c447194332dde29d23e4c7c9157e0a54199858b0be617842f785e90ad2159c4d88ad326ee296452889db14de27ac47a8ab1188a0294054897d13fe13741c992a894df0f2c9c281a707ba1c5c56a4a518f922afc2f785e90bc217cc2b489b1052a0ccc52883cb14db05b41b44a518f922afc2b38ad30bde17a42f085f30ad226c42c5842f0862294472b87b3304205b40d981a7262a605405288f50c762b3c4be92ed1561294655b85b88f93162c2f985e10bde17a452883cb0f362b5438e8ad30f9215b44d8896913b616cc565875b07de5c9c0d389ff04aa0e84208496995aa1f24217843112d250ac5378aa1037647d45364a518e3a2b4c14a83330be617842f785e909ea15b44d844f582ea0da21bfc72315a90dee2f985e10bde17a455342958be617842f785e914a20a541bd837f13b613d456e8aa795a615b455389b095bb1c7427a4a2387b6288a564cabf0ace2b4a27acabf0be617842f785e90ad226c412b8ab71cba13d255bc5b7157e159c38b8ad286ff0dfc541ca830ac22ab638e8aa89507156c54f4a3f8ab6158c4d74a1f8ab62b221bfc55b147e29441bf85610ac62a0c5648a1f158d2a0e528837b150615842b1871d137a2a9e0b78a9b84ae083454bc22d036128fe2b0842f14a20dec54193fb0b6e162c2ad8a3e952710ac2168594947f10ac2168ac71582158c4d793850b2a232e0d387db04aa2b14c5284e111e223dc46488e31036248c5498a3f155e4fe44654a3f834e095456298a511ee248c40d87db085610b4ccd87e1147e25e435a80ef322a5344a514a9388e22abcccd87e1147e25e4c8a84a32c112a0e2ad856113b21c744f34a1f935e4e140d383db143d29fe216842f0862482c2a0920286f70dec2b08a8286ff0dfc543849d14fd2a0e1bd82950ace1f4c5418abe951f139cc6f4a8383b2162c21784310e462b542df942b14de0f5caaf875d306d29b64be89e3814a31121bdc29514a210c41bd8a8314da0dfc5438a7f093a2a7c4f18517235e0d7c8584a6d83b210bc218855b158e662c4d79385034e0f3c5478a6c950707642c585f30bc217bc2f4842f08622afc569856913624e140d38a83079e29bc547d42b0b752a0e2f785e90bc217cc2b489b1270a069c3ed842b085a23d455889e315062b2c0de957b09b6118c3318ace950709242178431285629bc0dd936909aa2a824f1c42b0862146429291d686f70a542c5842f08620dec4f18acb285616c45378ad50eba557c3e683d7306d278e1bd851314a22a0c54380230bde10ac21889e30a82400c8318f7907b20bf408c82f72049278e01185ef085610b482e8ffd1ef20bf41ec89e3203d2a0e5418478951747cc2a091ec95070774289842b085a2a0c2a08539211219cc8594a838a2614e40ee842b086242d4845867386123de223cc2490a26162c216843106fe02c453f8039093a10dc44f88ab11b211f4c2584790bae19cc54191df097a5004554871515592a0e289854109f204dc29c90ac94ff10ac216843123ae15048ea48f5885a10bc47a976112f923d6a1185a9159d0dee52882950ae20dec47a8a8314fd2a1e216843120a2150482b4a838ae2076438a85be94ff1f6c124858b15721f84ccd898914922aa406784e3295926861fc94b11132517247ac1d9034e26842b188f5137a097c97d85be91eb4e1447a89ac9343069c5698ab1270a23d63f08542911f)) (q (ReplayFast.packedGroup 6 0xf6c519897914950b8e07a8a3504ea00842f882e3139228e4bc398412e26501c5198a3b09161f6c12a84d527f6290c0e2876331c90b8e0ec97a084f7198c97b42798eba513a121c5990f0506ae27085a327b503d6505827b133606ac1718a31048609d4010827100261f94aa4896101ea4e1c4e480e1019a403c821836d207d03d607a89ef2a92258413782710bde29141718a3104ea178c01085f1002609e41f8982114961a9c4e480e10d2a033480a836d208109e6137827101ea27bc2f78a452a92178c01085f104e6004c1f8982114961a9c070907081eb09ec4cd82e31462090c3e48a33129a0e6419b827905c628c413d899b073224d4c1089c907e2292c0c187c9146609c41b2871d147a05442d5908d056a03d249ad821139209ec4cd826f06ca1c748438151147909e613a826f04e209cc87591ad228a09e4892433784f606ac4cd42e384ea09c4148c38b07121eacc51427b84ea09c413d9361146109ee9978243148e097cb038a450fa21f24519841b14961d7450586950f0224d444185e30be21a9c148827b22d90a4613a826f02da0fbc1b4427b8f9228cc13889c92abe0db4891427985c60b8419b833504f609e414842438f9228cc50583d507a6292c97e89c8835715b452340f5848606ac07a47c984ea09cc1f183c104463a8c1e141d783ae1f224bcc27504e60fac9b249759472272451985a31f4925a63ea93e68f131f6c9f347878f121e843c349658f661eac1f196df0789256e1f2928e910f005409480df29312186430888692af370426d94fe924b181cb8548f58c5e0b349a448e5878a0f043428dfe91bf174c60648dd8a6a4e02465c5671ed921f63108601056e191a43cc6070bfe438a0aac03d02a921de27384e1163d05560aa843a90e71f3ca33840e908b211491791970922461a422d195233e12648c147f3ae524dd23f0d05523ca077c85747c984ea09cc3ba83c88f0b091c122896a8eff16943c24769802a08d4083810b036a04840d846a5b02e4bda347c6090d4917de38b85b88be7139ca2f45ef8cca0b4a2f4c8970819178633482d88b53437c34791828b2b03342bcc2df202d150ec6e97c488f33e8c796443190fa210a217c73d071d10b6a5a969e885700cc46f4411a44e412a1bfd1a916e2465a10cc21924650df6126979c852b13542fb41e989ce1b5a0d3c0a3324904e689890d5060245b2093d13121aa0bfc816411982025a2a07cc3e929ad03d61eb936a80475db44794015885610b42178431002a008c439959d0aa6665ccca87ab0f6608942c080f510f214f407c872306ca0d9c093811913be46e48e1841d21de181c0d383db1ee104660119995332e27042b68ae681f310c400a842b0046665407a907310f103d607c80238232008c00a842b0862156c2b080f514262b1a07ac1190ab603d409c871d13b104e601181390af21c5c08c871d143d04e609c8015086210ac14a853d029e07a42c981bd1f2a20b44798717049210b41be859515c50df6c2392f509b626343f08abc83d3164c12487cd03d10a5609c8717049204642ad8a1f15262b14ac28a9e827304642ad8023002a10b421784310e3a2b043b494db0b0208bc98387b30f6a4c54052981509a618ec4bc8ac525da2aba08cc023002a10ac218811914262afa08cc51301ea276c011801508622b242cf811902720d9453791e8827303d428989db0b3e04645648023002a10ac28b836514de476208cc015085610c41bd40f5804600542158431331a03d408c813915962afc2c6829506f742f485b851923f90a560b680228273156c00a80f503b266241fa8a9301ea2a7c00a998d1582287c2c898211195046601180f50fe62b22089c6b331e903d600a842b086205bc29e40278a2a42d2011c7c900461c7420840238f9217cc2f085ef0bd226c42b6871d15a5007633282d6802b0dec08c81130ab6158400a8ac50e3a2b7a00ac119022615842ad8295003a03d4064858b085610b42708015004e11a403a80a5108a0df200ac77f13c603242c58023002a038c105820702724e140d38255308e23f40d9889b00ea21144ad892512c9009e08c8113003a0decc6497270fe500761bd81190226009c00e8023002a158c20889b90a861f841bf89ab133204640898a3f01ea178401185ef002a1a5c07486a914fe16cc2388a6a86f70464089837b152610462b0856313790dfe4c289ac86f710ac216859506f60464089856115510df608c895702250dee4f18119022603d4011842b002a10b4071820b040251d40d38c4500ea1f6c2d484630cc60dec2b08b5486f7046408980f50192162c4ab825124910466215842d08ca118cace87ab332e03d43dd85e1004617bc00a80e52e46029c37398c882270df407a8201040e082c08981191482069c064858b0be617842f785e906f62b4c2b689b127461f9c0d98acf014a53cc4be437b8fca1072089c11306f61c743e4437dade203d21bdc5ef0bd217842f98113136215b45694139840e08049ec4113822603d409c8ac90e2e03242c585f3004e10bc2188ad506f6276c105820704020da49ec8353285616e21bdc3dd11ea311455880a529ee25f209cc7db04aa162c21784310e3a2b4c391972715aa27fc1d0813913b60f74208875d0eb629ea09cc3a10fb609542c585b315961d6c5118410822703d42f081132e4e) (q (ReplayFast.packedGroup 6 0x28344c289a514211dee07a831906360ffc4dc87db0ef525f613a827303724d944c08a11083625f44da498581ea0ffc13a82710fb6541c44c88910442270448049758e5a09d413981b926ca03d416f89cd04de0084009897507b20bf41818a632a4e03847f94975af4216aa3bdd6d914211cb60dc802100261dec396949312ba03844e28273202e218e0678a148e5b1dec13a827303724d943968a108ef709d413981b926ca218c4ba877b14c525d613a827303724d940108013128203844c7901690c709cc43183d322652506a4981b890c7218c0dc8941079a549c4e7494184e644ca431c1b90042004c070877b1282273c20d897d12e907a635a87d72602218c0f4494187a616aa3bdc27504e606e49b2872d930244ca0dcc1b904de09ccbc3921084331d743e790fd0432513a207c7590eb61d74b3243b791224b3c44c83ff01de09444a0837904410dd63e7980128ba2552172c3b705ca0ee20dcc1b9145a1f3c20780f507fe09d41388f7d0c761cb44cb824d130a28bc3328a0d144e0e5435a979d22ba37b488a915111221dec1ba8900930b1cb44cb8a2d037209d41378a29074645741b483dd30fa05ec4e2472d881e09c4137931a837306e450844f584ea454a207c1b9142203d44f684f5037217d413a826f0bc617c413885eb04e628b450789850f9e445c86b9133051e0c6c1598a0d081e5ac444c8891144227241fd824d0e5a5b744ead3fd145526164c28a10939303d41ff827504e209cc88b913322a60a3c18d8319076228341fd822113831ca4b9c49bf8b4229e2439c4d91555165e2cb8aaa89eb21cc50484f514c203d40dc8a9504e262c2439c27504e60f040e589c5037221cc1ee8a1090e721cc27a8a0c90e709d413983c103960f0c3ac81d7037221ca4dec247289d21ce50889ed144a27141c9859910e526de13a8271145d13d613a827104e60f0c1e087b32d3906e6c45826f04ea0da44be987d02f613d4c7381b90bc600842f8827300261a9c07089b51f6a0f7c4ba49b5945215b44cb41b99316269453089c731ce2b8427a81b8934b09d4138838b07121eac3e8c225083906e64df824b138e2b9407a80ef04ea09cc1ce81b931d629da0dcc7d101ea1ad41ff827504e60f0c1e08759037259424d0c27504e24d824c7c9cd019a259a23cd8412f0e11e2172c2e50c49263601085f109162a942c785a30b422b5c4f093fb15c125f6c10897c89eb09d4137841b09ea61f24bec27504de4e141b4871d30cd25d64c7856d13c924c613a82712d6217d42f185f10bd64d8451789ba8e6b063c04544c78fae1acc99094a485c709bc0108273002624c20c3c54512f503d607a81872da226344e084dd136a260a0c3c0f5030e09d413882732da255bc95e83290d621eb43da8983045e089c1e492bb12ce09bc139896b04aa25741e6913b21be0c04be74187830e04444d080f504e209ccab792bd06521eb411382e313ea107413785e3004217c4139801327460fc407089ed0d4e48b21fec55714ad0b8e07a818705c609c413782d11efa02a44d2856d0cd22a42171d56f04e609c419482272a51061e12989a101ea0b8c13882730fb625d40c384c72a0e26f4ab783290f761ac407694eb07fa294a263c975098b09d413983f9a2ae0eb489d4187875610244e089b5140625f4078825304de09c4139956f06521eec35887b5045e08d4a758a5d030e0e5416880a9136d061e3ed83f92c0a4aa444c858b119e131c262844508de155c2c38acd15ae1cd40c38e8892eb03d44ba827504e209ccab792bd06521ed4b9d8a7293830b8c1388273257a2ad24bac7db04a60b8c13a897527b6541c4de8a6903ae2acc2c9859113ae5bb455d49bd912e248c44c88cf103a1acc97194c10db201d4222986092eb0b8c1e5897514d2283c1378273137a5284182830b219d26f6137827306060c2486743fd87fa09d413882730fb209448ab913b223a0ec44dcc3b306e60dd499949b584e209cc95e49a181ea09c413992bd134126c61e59986929b43f47cc894c935f0fd4cc349ad8e520e424d5c7cf305d268607a82e32da226844c6898309ba2ad24d0c26f04e2267686f911d056645924cdc9a50ac62a124ccc0f127cd263607a82e309ce26324c8d42327b6263626d8972931316949ed498587a2283a4c0c981138a0f3c5074981879a0f644e6447984de09cc23c497d944e2a341e68a7292eb09d413983c1078608bc3da980492c303341ef8cf882270944089494d92fe075c4b347c987a2600219bc39f30250b8e08686c9300909e62f885e30d5209bc1399841245903d607a8a3504f2291451c82e3066e06ac27089c927b616841fa8a4a84f3282c51c87c912c203444a6827920691f2613c8a39066e03d451a80210be24f6c2d185a10b1e1f244e4494d84f20cdc07a8a3527b65e84c208a39004217c42d0858f0f93292c521940709164fea13cc01514720cdc50580f5146a17d42f185f10bd61f24bd0984104aa135451d9923280e602452581d70d32168413c8a328f93005451c8a0b01ea28d42fa85e30be217ac3e497870fb6138c26a89611476648ca0398091392075c06a8974926b1acc26d97988f93282c137827324591e0e0d18e528bdf452c82a42e3866e282c13782730b560b8c90845ab84de09cca8b42e38bc617c417186a8866f282c07a8a35079a) (ReplayFast.packedGroup 6 0x4fec442941115110dde1bb87fd1262293a3fec185079603d4a8393db113222442d08591103a233c96788e915321cbe03a80f504de09c4a3d942d28e64ed4ad988c10ffa47ec463437781ea06141e587cd06ee541c9ed941f113222442d08591103a233c96788e9005a2a64262d47b285a51cc9da98272b66230445c880d115a38142b1929a86ef094c0c283cb01ea29f41bb8a6303ae28445449559241a23c447b92cf103651cc18394a486ef03d435b840f0f9a094c07783ff04ea09c4139872f152213144fa828f304e442c88983b106ed1cbe07a86b7081e1f341ff872f120a21ac6cb8a10898b1f3412987770cca29cc26285ca94e709bc13888f710365ab4971498d94e627840c2898d07de2a324c6c18507962632539c983156a06141e58e5d15c229cc546898d931a4f6a539c18501ea0f9c5138a731d130334cc84e5da9ee03345134e5785aa27b2720d3c312cd38ee50e81ae97432e84bf94defae8a48ac6f74ded80de56ba67cc65d0ca617e2622c7d727d930362d098a496d30334a0d4ae7950e083a571c0c50d0e0bda56fc6b30d2e5f3a56ec10b00512b661ec93da95af0f2411f8323272524e60de93af2d0a24e256ac4e704a64e9a3b8d1f10bba4e6c96c8771017a0134afe80e525ae16cc17485312b6d2b4e05e804d01ca57f4309867b0d5a501c3544acf8002001c0ac4acd807e0afcae78a3689f304dc27c41ed817207b2565c24932392b262d0997c916722cc4634ac78df214bc99d4ac58c5e09c4305875524e260cc325c6850bf1192632585cd0c912b060178ee4802b0054c9c415f802a057a55fc01532d12af600a996495730054cbb4ab7802a6532558c01529b9048600a8120955f005471d4709802a1c22556c015311d2aa600a9854954f0054c44476d802a1db2242c01509092a8600a986483a300540e84a9f802a62d2549c015313d2a3e00a98069517005496a4a87802a5262328c0150ca12a1600a980e95070054c0f4a7f802a609253dc015305529e600a943094eb0054bba4a71802a3ef2537c0152efd29b600a94a694d70054b844a5f802a5bda52ec0152eb5296600a972094af0054ba44a53802a54da528c0152b61023600a808c8133005404c4a4b802a553a524c0152889058e00a8162948f00549514a45802a4c92521c0152a3d290600a949a947f00549224a3d802a49b251dc01526fd28e600a9362946b00549554a33802a4a9a518c01525dd06de00a81b6944700549604a1f802a490a50ec015247d284e00a92408d5f00543574029802a00a22fcc0150bf1282ea248786940f005404d992d025927fe137827120c126ee89f82b7221517ae2fa85e30be217ac4dd49ef87e228b213dc7e304f527ae2fa85e30be217ac50689a12db9279e1c9899f0ac6295a4f1c26f04e64efa4efc93f024d276e0158eb705763a7a4ecc66313ab1cec7a849c98f6a1ba23e4c27504e264f2376c7cf0f91090e1ee82428a37146c37644218d6a108245bc603116d270626f93ba937f0f7467c49b584de633a4d8c5c530f1248601f8920935b563474c49a58fce4a4a4cbc60130a125d6128979c92830644c5b473f8d8264ba084c015062e03d408444fd8e7e13f242cc40916d11e9e1ef93a88b570bf442c44f58a86431486a82b91f6d13164df8a9487675d4486f431b87de28420e2c01504ea09c4b588a210bea178c2f885eb2fe215844ea41b98a4a24ba0c2c0f504e606140e29481002a0ecc0c2831b037217d42f185f10bd61314a038a1512ba6104271947714224f6c2c5859b0b1e085450e8a2527ca05bcbf844c583720c6c2f8802109164fec0c28a15143228942389172876725d41d9831b144e06142628a112a0e226447c825503722854c52859b0b1e287451293e5063606e42fa80251da216d40e6933b0a660ba2262c94107670c6c0dc92fd030a13d426281c501ea0ffc13a827104e625745138a1101de1ad412887d927d244cc88b889107620ecc3fd89b9120206044d68a0c898b07140c280f504e652020e2c27504e606e49b281c5141e0614c2085aa838b09d413981b926ca07143d380f504ea09cc0dc9365038a29cc4a08a630d6a299c0c282552f9e1a5c50741c584ea09cc0dc936514ce061418d80210be2501cc05848b1362298c9fd8a710b1e4f6a0c2c31b04ea09cc0dc9365030a13144cb81c5079a1e9ca0389b0838b26940c2831b037213140e28a79280e135453e49b194d2135453349a5928206124cbca15063606e4262818509c213545139407143125d613785e30be209cc4ba498184de09cc86349758d524842262c27504e606e49b2826f098a44ec86f82fd141d219e08188508f4f29cc2708a66838b2a342708a78830b26044d28975079a26c40e287a6830709d41388183030a27c4b5889fc8f4f094407a80ef07fe09d413887a710ce265c51487d50746105444c82210306061450696b1144126c64c08975079a06e418d8a250b6a07344d888670c6125d64ba87a710ce5e424d2c975130225ac1e6895c930309d413981b926ca259c1378a0f14ce6104068897da02e0bf47f9497583724bf418d48678e2e06e23d3c31b04ea09bc536437790d2219c11083770f4d1deea8392d106411cb653181bb139d0c6e396827504e606e49b280f504e225d450789c5037609244be84f5222e0ecc18d83190ef6)))) (q (q (ReplayFast.packedGroup 6 0x204c3f88e4b1c92021cacc8647037626e419c40b384a603bc3eb86b511a22324a38886b103e23c448f93010642047c08e85cb2aea1b6402d802d096e19c42fe82bd0d3e244c48c9257109a202c4098e4b1c92021cacc81bb1071000600580db0196071412980f50fae1ad49eb94c103825c6c1bb8001193615d42bb82e4800303d41bc847508ee109c077826500024bd456a94f325da23c4016805d0bfa187c471869f2516244c3af80b309e615ea000c0f506f2164c2ba857703b6094c07a80ef088a1f5c07a86b507fe09d413880010db24974493891f0e521514ae092cf030207a419040018c7617f430f89ff24ca244c48c89150fda204c3f895990c8e00042b0844c86f311dc12980ef0fae1ad4980943710d24b3c47c881d123e172cc8f811f2aea1b6401685fd1d1d0dde065825300161f5c07a826f04e652242e585750aee076c064941305cb111407a86b507fe09d41388e330dae523c49387290a8a57040c081e986f20e441fe41db84a603d407787d70d6a0ffca5284c71076205c31d8547259e24044ff832106f222ca0e0c0cb0016036c0e293d704a603d407787d70d6a0704434892726020c84aba86d90c4218ec2fe81db05ca56cc0f488bd1172522447687f10b9627fc2d785670c8d0b9624f84a329e5076e07a80ef0d6a21a419094c100be4c049eb80b50fae249caba86d90bfa109c0ed81e90b46223a0f4d8af249a56ca0edc1d901ea1ad43eb89270db217f431d867110d20c841ff827504de0084132801315960c1c18080e10ff23fd44ff86f10c4a240a0e2c18501ea2aec53e83f307ce28644eb943914d1070612980f501de061440e811d03822aec53e83f3143203344eb41c184a603bc40e811d023e1f5c47c85cb07fe4f5ca6080b1094207042a3855b0442076c2d788eb1156612cad981e8838303bc35a81c1123e4b3c98083212b66495494d41c18d6a55d436c984b24aa564206dc00b0fae03d435a818507960ffc0e0897301b62644a8382552f9e16742c88779113222444bb897f1202233c394942d088a1514a98897a81b703d44b580db12aa515c47b8923249e25720e0c25300161f5c07a81c10be603bc35a86d7124e207408f802d123e4b3c46780c9030a0f2c9068ac90eee1b3413785e30be209cc353922d01ea28640e284c5141907060e0869501ea16940778ad500ea1ad4a51863b04a61f5ca2b92b504de09c472b41c18d2a03d435a8253159203bc3eb8a1903824fc407a80ef0d6a094c56481c110d20c84980868d0d221a543eb826f04e218ec1bb88d1103e047c08e8075057a016c17282d512950dde07a80ef0d6a094c56481c110d20c84980868d0d221a543eb83ff04ca4f5ca608427016a017c1bb82bd05ca5294a7988170b221de448087f90e661cc4459437781ea21a498093d7016a109c07786b50642188431d868d0d22094c56487d707fe099456a85910ef227fcad987f9120622e4395890885cb22240c283cb01ea0ffc132802d057a216cacc875d101e240c05982e483831a3434a825311f220744679559023e047401693d7016249ca065c0cb0015036e0c280f507ca39044ae40cb8d9a09e44ae400b81ea032c077800b01b606141e58377038227144e787db288e274a0e0c253030a0f2c07a81c1076e0334a2c881b11ee225ca2b9507152a298c3b59664838306141e5859303824f6c50843fb905a60c21bbc02101b6004c07080cb001606141e5826f04e6094c1bb89c5139a075c1f389dd13d21ffc906437784a6061407a8377076e0334a2c881b11ee515c1fd83f114ed0fee0c281d707ce2b6a1dbca0f03ae28921bbc18503820f8c50741c184a606141e580f5019a20bca2c40cb8016036c0c2895512ce075c4bf859307c606141e593db12d5002e01080db002603840e080cb033e03d400582df284e2712005c0f5111651cc00588688383036c0c283cb01ea25544b9895d049206ec16f865b28e611bc434886511f2233cae08885285a51043d087590ec6172c4bf858b0b3e151c2c0897709f625ea065c0f501de008406d801301c206141e581c10196275c53e8a190fb62da2065c185079603d41bb89c5142206ec3ed950727b6507c8fa81c5113222442c980cb141a207446792cf098a23a21bbc185079603d416f943728e6033496793e1139d07060c280f507e2067c4f48e891459067e07a827313ae165450c418781a22aaa06dc18507de061a005c0f50d6e1d743e6825301de0ffc47c881d119e3e442e594a525c651eca1685a1005a017400580db0a8a241443581c081b74a6c22686232b45002e21380b1030a0f2c07a8265116a22bc40a800b1176036c0df95b329fa51020c3c98d030a0f2c07a819f12e625ac35b87db2a0e4f6c44c88910b16233ca3d942d08de0ddc4c5859d0b2225dc4bf81cd03ae160c4b384fb030e0fea1bbc18501ea0fb49fd896712ba54444bf419f86ee1ff407a80ef030a0f2c3ed819f1432511c54c419f81ea06141e587db283e541c44c881d11d200b444892cf119e4f6c35b947b285a51cc9da84a10162067c2ba81c1898a1cba0cfc05d084e01d40c283cb2a0e226c44887db04a603d407783ff04ca24142a2929b116a22bc00588bb2b6607042c687fb130a0edc0c0819f14aa54344cf47fd830a0f2c07a8a7d152a0fb45318a1105be196ca39846f10ca) (q (ReplayFast.packedGroup 6 0x17a2005c001056203d400d826f04e209cc0098979001625744b382df01e7442c86381c1056a02ce4d080ab1f81002e3bb818507e225e4005881d0042076400980e1000203d4137827104e603bc03d859510c602ca069c0f501de0ffc13a8271051e27ac50696b129c62882059cff3281e403203dc0f501de00840ec801301c200041378271141e263ca7c9215056a4032005c02103b2004c0708001030a0f2c07a826f04e2226400580ef003a53e40668279201a298c159840c803b06141e581c5278a10341c989ea801722644448185079603d44ae896b00f6259a000c185079603d4005800113160fc44bc83f512d6259c4aa895d048e06ec00e8889113201ee9e49440803b0004005898b12f2259c13a8271106201ec00e833512c65ac44d089b712f625442b2898680f70004005898b12ba03d44bc896705be09d4139912e803b0994000800b131606144ae83f512aa09cc137827507962524010801301c20fc44b5824701ea25e44b382df0376007407b80f300f6034c3fb8871109e1fac42082710166060494885cf067e061cbe9836d2221061e000818500161e644c541818002002c4c5895d01ea25e44b382df130102ce137827104e61a2c18690c313c60db4276829680f73fc480c81e5029e00ec09a935d0fd640a44208660803b00040c2800b13160fd44aa897912ce06ec1f8895d04f203d416f896b048e0ffc13a827104e600744b1807b03b6443203dc0f507fe09c413982e30441007600081850016262c1fa895512f2259c0dd83f112ba09e44b5824701ea0ffc13a8271071206041104001801603d4077807b000206141e58021002600741f8897907ea03840598187037e27144e682df03d2600444892cf260227843ef89d301a25414345943e83d306141fa87d50e2e27920e1c2df01de21a444c81e8837f002c0c2801d07e225e41fa8021002603840c381bf12f2283c0dd818507961f6c8fa8a14837f002c0c2801d07e225e41fa8021002603840c380f5019a06fc0e18899103a58242718a66838706141e59506837f03340c2801d07ea008400980e101ea09cc2bc4187816603d407783ff04ea09c413981c50e5a273c53180cd05be09e480c900b04420dcc0c08389149d02ce1288245139d00760058185003a09441228a9507de27a200ec00b145a01ec0c285e30be2061c53b81d707d20f8c0598adb13d206f451680cd152a03d407781850796070c90a8075003a226441881be803b06141e5826f04e260043ea801d15c9070e56d89e9037a28b406681850796206441681bf8b2e07aa0c3c00b145a03d4077818505be092c0dd81c3037e27a41f78a95030e205c40d92cf112e07a618f87a33051061e0c283ef152a03d416f894f01de0f2c13295071122224c967885f063a061ca828117062200c402d81e8849703d416f80ef04f203d41ff827504e208840c0824b07122982125c27104e6092c171c36f06e6443a13cc0f505be06141e5886911120c7c3d29440849706141e580f507fe09d41388273076a443444481db84420dc48a141c5830a27bc50840cb86360612005c07b0016032c4c1877701ea06142f185f104e62574353869505c645041f482df12cd032e4b780cb12d61f3c0c283cb2a0e168412a8893123a61d44a640cb80021f9c966400b83b6002c27181c480171ddcbc3800100161f9c937400b830a03d4005949d09ca0fbc06541db8eee5e1cc2089b4838b06141e581c51422103c34c825331ed07160c283cb023d032e0c280cb07c603d44e293c31399032e13c8a11142a032c4e24183819a53d203dc1c5030601ec50441c593da03d40c2827504e209cc4d089f1038a270c1f489f305be442c897836d226107164d089f1030628244f68959030a03d413a802104e209cc00981d9019a03840e283e313e60b7c80c900b06da406a0c1c9ed12b203d40c2802104e6004c4bc83f513e603842ca89c280f725644c9824b0306006c00980ab13da03d4077894b030a0f2c1ff826f04ca09cc0ed89c307de0fa44fa89f313560b7c44c88931f8244ec863822110be045403b807b038606fc18981e98fee212433041db92b2092c0c189ed01ea03bc1ff8185019a07141f1883713e507160ec8777030a27d41fb89bf03ae28020e0c0f512b20a3c4b1419f896e462a08fc4e30b424f6a065c7d9030a0f2c07a84e5019e507a059c6a705c5002e13c8a268003032c07a80b301de00040c280210026002c4bc83f501c2047c4eb8a7d14d2286412280cd05be541401085f104e6122c54c84952041047e05984dd0001002e06580b30002061408f83e9033e02cc000800b09c62a62005c0b30002009400d802100261364c6c8a67142a09443e7800a823f02cc000811f13ae13644e9411f8166000408f819f90e62aea08fc0cb016600040c2802500360084009811f09b263641fb81d71546258450a411f816606141fb81d71432275c55d8a7d12c22aca065c0b3030a008400983ef07c60384065818507e200841f7801301c202cc00084d901b75e1c4da40cb833e29a2059c973000213544b7400b830a0f2c07a82df1b222002000c185079603d41ff800b0d6a1f5c06d80cb01de094c0598001300655cc4c895070ef612dc44c8891112e2074967892311d24c04210802d00b619c418385fd0c420af434f89131232245492b884d1016) (ReplayFast.packedGroup 6 0x21c2c6c80924ea3b122b9c83f2c0615142a3c20f0a8e3c4a2a2cde7041e3c4c74585450b1a17fc31d82bd0ae515166f3820f1e263a2c289858d04f2265415e85448b272034560458d807a386c7178f4912223b122bdc20f1e26395477e45798b8e2fe4a7d8565102115de18684b5248d15d694a85488ae73c5c13c826b047217141158e71035e2b04ba293348a9300c402d82b5010d151e72a8e1e8a8b4ba45604511841e395478944f395ea158457c44d984123be2262ceb10a823c82250c363083911e645588d91d7111de23b803d0066382223bce7b005e387a23aceb1107a39a2226c36d309d103e31789a6881b06941ffc03d2b990ff60d2935087cf18b422c43b7abd200a21dac5e528110ec601e892e875f150494d43799d263aec7548ea51c7a3ac44fb85412fd10dd633e87990d4d0dc615b8e9a84cb28dc303943b2d25090e0d181a51c3508ce01d97b0841f083c11983750486170c1d7871d06f1092e0bd997e8467090c10785c52bb9083e121858b0466170c1b8824b06e2162c11993f502de170c10787c104721ebc2e2950d014a3d7c1328f5c86f3555c6ef4373999a1644663424b935e0dca107c20f03b20dc2107c20f04960de40bd83af8486170c1b943798496083c0b6837486ef4b9c5f585691b890dd612185c50e2e54d21b9c3730b3a16346ec43739b9a16446e343219f122fb2125c20f04860c84125817516dd092e2b18c72841f162c119822b0496083c1b8c3710e460c821b8c2430b860ce61b78c690b22318a125ce710496090c2c5833886df164c2d28dd8867317142e185091ec21c7400f80250f723d7c2e28233147e54d2125c24b0b86171c96c833906e23e3439185c30b8e4b64121931306de1a546e184db1f090dc6125833906e2090c2e185c70ae637546de8d1909b61c8c6ec86951f250dc67cd87230486170c2e3931306de1a546e184db1f1d0dbe68c85911a3d0ce61b785c304860ce4787436f8b86171c96c8f04867315cc28e8dc6866b0954be743218486170c18fc31f0b3e5e9a18fcc630b1a317a18dc5ed0bbe1aa2125c6ab0b86171c96c82430b161f043db823d0b8a08ac11986110f321aa410885e50bda19f43dc9525078e1444436824b1ce25e6c146833106363d6477381e1063d0c6e18d87b704660f1c12185730b263ba418fcc4918560b7c61d431b8f6e08cc1e382430b86318c68c8d8b1a96078416f8edc8497162c11582330422170c2e392d9048618ec125831b1cfe3d5c7bd81e12bc10c6e2c5822b0466084418f84bd06350c7e12185c30b8e36f42c98c5c8637162c11582330422373c2a08f8e84971edc11983c70b1608ac10882430b8e380c7418f591dce3e1c7bb81e118e6312462e8c650a920ebc3eb84db0d664972121c24304963c12172c80b1581090e9a6824285c7184c354427980b60174760426588c21ba2125c4931e15091e00695d08487170c2e392d90486399c2568f92848712ac25b8e5a8433040ca0284d083d7168490741e98d8a1b0408b41db9ca2276a0ebcfc316d60f445b641c5ad460a64b4d8287051225045228ab083871f2c1ef86950efd07064b29741071a1ea43e841bf808252da0c3d3952d820aaa0c0c3633121045e38d870b0bf103deb95870b147103ce0798bb50ada3562079c5670ad22ee206dd95f19b615a45c740d3b1c624fa065c66300f701ec5fd856117ed01ee2b18de8803b041c0858162802704dc28f84f680170d4c1ac928e80030074000807b030a09bc010827104e6004c065800b07c60fbc4e680e1131e03dca7c400b819601ec00580d30192034406d40d381a6032c00e8001030a09bc010827104e6004c07983e901c23fcc07bd00d0566049a079c0f504e2298c4d189a131622932069c0cb000201ec00582b10036004c0ce807f015611e2065c01d001606141e58a2d141e0edc1f483e3138a28441ba8893123a090a00ec00101ea01ec137802104e209cc009801d03b203842ca80cb00ea01fc4f5828f01e5032e13980f5000201ec00e8021002607640708595030a002c1d583f70562006c13880cb051e3efc055932f222a0e6c51440cb84e603d4000807b003a008400981d901c21654158801b04de09c44f5819d01565dc200ec00101ea09bc1388273003a032c16f910b218e0acc89840cb8196271200ec00100f603dc07a80ef04a2034c06481171036207444b81c30dda007207bc0f504de09cc03a807f01ee0a3c15a939113d503de137827101e75f1486240d3800203d4158801b04e209cc00980d322163efc16f80ab033a62c44f540d3800203d4158801b04de09cc009828f01a6431c7db82df015606744f540d3800203d4147807b04a2002c1588185079609d400d827300260acc20688991122220c07980ab1f823f1416f83b101a503ce0c283ab08120fdc1e580f504de09cc0ce89a102da27ac53082df0ffe545410c8a5b0b165b2a059c6b52ea501ee03d800b131606141e580f504de0084139801312ba0b7c4b381d707d20f8c4bf895501c225ac3ad85990ffe26f203dc0010562006c137827104e6004c079400b80160004158818501ea006c137827104e6004c4bc83f5138a273416f910b218e0a3c15a80b31395002e0008185079609bc0108271002607641f8897901c21e1400581bb0e5a259c507898f00f653e4806881b0566))) (q (ReplayFast.packedGroup 6 0x10d444f87ed04723b0425e84c5089108e62bd822b1e2e004c41f8545086a22843f8826b1e7e3a82115c08308be57bc02080131e1615ec3e0822b11ea10741b582390a8a3aa47568e6901b210d425e889f026222acc2795e51d3a3a5c09f80bb151d08e604182cd25b908ae041845f047208ac27c8ea8847313e4749422babde020c7a58f0b0af615147568435251a3e72009c57b0896147c00995a7269a57bc11c822b1e523bb47218e66845712842bd844b0a3e00f40098239086e227c92b95ef269a569c27580830456117c2198e9706f23aec71e95f9062e1072009c44b026e15ec28f822b007a3c2c041820f1e26004c25384a909223e3472c849b2bda15140ec87f52ab5004e2bd844b0a3e00f421b88a91052004c7628f40802715ec01e844b0a3e10dc4548829010608ac22f8ec51e7a15ec225851f007a10dc44f88d911561fb47858541097a0dc4009444b841e3c4c7458f0e86e3175c2ea847b000a112a115c22b0af600f478b844d299a228c48b83712b4e4d34af7979b057615ec2ff8f0b1db639347a786d125110dc678283710af600f478b844d299a22843f888a9105217fc135822b029e10cc1078f130942144432085371d820adc793856d1d1611d229bc371094214443e087af1e161b8422685c71bf11446785857b007a3c5c22694cd11421fc411586d10c7e3aec43e979a8943020c022822b0562642a1b8c22b0562020c5688f1704560dc4bcd444d8af63c2c2488f05047315ec78584a9094e4d34af78e66845715ec01e8f0b041e3c4c2e1822b25e208e478b85ff299a64fc21d849126de144c2dc95ef0f2e3e3211cc22b094215ec44e8f0b0106171c2a282cf2cc6198c11c422b89423c2c04185c711421fc4115844d0e9614dc78b8545059e14422a2cf0b0af6124425385c30b8e3aec98e8eac8a6f151c2bd444d9e1615ec04182390152029c2bc86cd0cce3c5c13585ff0c8908e678580830b8a171cb5480a5162508ae04185370e9611342a282cf029e08e42e2822b03625aa2226c8a10fe2227c09884a10af63c5c13585ff0c8a3a6c041820f1e2615cc1648ef51d963a2c1ae8f0f089a3bc22b9c5c72fa23c2a29bc8a10fe215ec29b8f170a8f09ac9944537810614dc2a282cf199515164548829113e1fb4250857b007a053c1078f131d163ac428f8475033a020c22f8ea90b8a5aa41d782cd1d2514de4548829094215ec01e820f1e2614dc7458eb11d8a3a8229bc083059e198c2e396631e151446331966289f33d2c04144a18af628dc42488a70c0e00f478592f1327e09fc2508e67092257bc7c644a1841e3c4c2bd833b0a26512a24dc2cf268d11de222843308c510a6bf7857a883b019416693fe881b0f74954427996aa370426e8b4a822b49647ce408384f2151c08a803f04f2020c20682b31c1e083c7898e8b1c5e145caad889f115223644148f7f1d8a385c1af8e08881b09e408a820f1e26107470385111c3e65442bb840d1c11107613c820f1e2657bc713841d2b52387a20ec279022a083c789995104fe382424d840dab8638d213cc20f1e263a2c0418115057e00c420684290a2614d419d8f6b04f2163473d440d847208ac0da820f1e2617142e1840c84f356ec70c8eae822b09e41078f130472171411585c3036a0454734840d8a72103208ac20f1e263a2c13c8e0d010606a408a8f271d4a00bc0a78eb108ea04dcbdf841d1042173c2628f82822b09e4706802f010606a411c822b036a083c78985c5022a3ac428c8ec510462014add84c50a6a2ff2121c5df0cd503661078f131d623d8c734408381b2386c13c8ea1048600c423b8f3b0106202493a81151e8e04dc28c8158822b083c7458f12810700c41078f130a923ad402e8e0501060b0c0888f170c1a3d1408a8e4d242e204429485411e8d11de1078f130c0e5efc7458f4681b3036473b44738aea393a06cc20f1e263d8c7a382791d4211cc1048f3701b23cec28b820f1e263de4185944b1e9d03661078f130a6e56d4ad48f411e9e393406c8f4488e7083c29c8f1284f309e4214c20f1e2608e42e2822b0b8606d4206c5f71bdd09e61078f131d16170c2e385130a7214d413c8e1b1c12387c717813707fa10343018e35263a389c2488e2a84f3083c78985350a7211dc2898e8b0b86171c13c8f471e7639dc2148243026e05649a8882124ea17442e7860311b2229400984f91e9e22742a0931d1d6a3d0402d84730fd509e61078f131d163c3c1078f130a6a14e423b85130a8a09e420ec2b90b86171c0d495bb2ac22024406927511523b1421d86031d223a1498e84911d0509e61078f130a7214d423b82790a8a144c2e285c70352128420e8803101a39ac3f688a926f610ec73f85cd0a82563a250c22b0472083c7898539036215142e285c703521074735937b1cfe38642a084a10e3a3022250c7af0b8a08ac1d084a117b910762898f17026e4d44301822b0472083c789853903621ebc3de871d0e460d8c1ae841d071a24fc16586670d563b4a2a2c20f1e2614d429c85131cf63b14410882311b22014add8eaf1efe0d747914279841e3c4c7458de7107e580c2a285730a6a3cec23b8e1f1ed6069476282bb04f238fa2b9c83f2c0615141078f130ae6395479d4573ac0620fc2a28573041e3c4c745859526a63daa2cacde7057a20fc0d08279005e) (q (ReplayFast.packedGroup 6 0x2e424bfc379055925ee33c876f0bf1220e006888292f351fc3a185f88427084c10f85631b5122ee45d8db692ef138c4b9c4dd1b31084e2b4821292df184c740496b849e2bba4b3c7730bf125960d481a51f65258e2278dee92c30bbc2fc495f8096587a376c6ed073a359a247d51b091d25766d58bff072a35e24acc7450e8217e2279cf3309e5161e3b681d10b0d2546969895092ab1a0c135495189c62d4a4a7c31701ea0bb408b494d809a551a4a5c23f28fe066a4a4d9310655251e33e85f8925f007c0cd491f89b217e248cc78f0f2a09aa48acf6707d61aaa489c6150d591946328879e92230f7c5f248af835222ba484c0a32e09240e114823b025d240662b83d31b0523b669f8395177123ae01985ff2c751d9635687650bf123a620b8419044e51aa471c1a31fb9236659983d51681235604c812e918f04a4b0b48c18dd6407245ec0bb11ca0bca061c0c31ce922ee6b8839d17c922e630a956a916b06143ef8a710dc522ce38e9352915f06947d848adaf1a3f5a451c28d005611d41c185450bf12276164846c911f0a2452e85f90f661eec344488b8096551a442c2ad150e287c11f488380322a3a43ec603094e60d449b4873845e089c1084871809a1afcaf4886890db08040fa823e889306140808abf0d7e4f74a5a8449323121a6072962301d1219641e996105c5164e40492750005055629281a31dc6055445480070b25215605d88552839218e0d1889d25d202222a3c6bf2bd201045478407030a64642a381cf143e050c47a83c50f521ba242dc8d509d1215e3548b1d0d59215605d843503f201b4225484f8c225c8a41fc25724a120f602680e4901f0614407483b85aa332241cc5ff2c2120de31085ff1e9a64fa417c00d2c3d207e02d86211d552066020961e869b01040328dff017617941a682f29023124413f480f94860f1a400c7e32caa1ba23ffc6e90d761ae454186ac8ffb19943f1931512be0de415747fb89f203923fccf510c2229fa1a6c18500520abc0e7834d11c91fde543823e8feb08bc11a814c81c3000407087d1943a20923e2c52f0aa50efe20183eb077e1fa423b45058a0a468a3e0c78f08ed1ef686f9035061245d23dbc229047604b23d7c099018e00a23c2c7ab0f761b9a3bfc1371d8a15047c18820843735b45f0821a8ef3369c1ca8d768ebf353c8c94759a1c244f418091a88e673d2c6c681268e6354fc8b6472f8d5e154a396caa10aa117ce81a90df05fe44ea23cc67110ad056e1c9828f0be500d609b81df006a11e40ad44ef8cde13ba395c1d30e03073c01446ff8c1236d2376c395074635d236bc47b2a491a7e8189183092e4602348c2890d591a36836914f233612448c5465b83220532325c5b31425191e11394348c831f8c332938c8c4b4a3c382462382c205c408445f784ba040411f45f3858e21549ce41c186860f8c0e045e98ac215b46024599837a1f2c1ef859929d24fdc9d745d78c262afa2e9c109066117460368069047d171e02e82c5034200bc04345c58c0e4e222e1d6570a1916e6022990a8b5f49f4ae445978e222ae22cac10d261d163612d81cb07ca08322bdc48b09121a0c2c245798802660c24d84750c95004e0098ad68aeb004c6f64573802652da0dfc013037d15660098ac48a8f004c584410f8026043a2a2c01332e1057e009815e8a6f004c55e40c180260302288c0132d19142e009855889f3004cafd44d980261c02262c0133065128600992188937004cc21447b8026564a23bc0132be111d600986fe889b004ca91444b8026291a0a2c013028911260099478886f004c9c1443580264a1a214c013128d0ede0098a3486f3004c9a24371802628c219cc01324e104ee009813a84d7004c3e2423f802608fa11ed55d2f4908e66708cda845702f45698e748427156c5ee420f841e15a42b18cd6841f2e1c2ad8b888413133ca5940d998ee0ce2041c3bb068639b2009c20f1e26020c2bd84331e16004c11580c90072084c22f820901b21a2c11c8e691d523d8c45b823d25e23ab41bc889f2b4e107492b99091d2d08e6041801304563d2c10940d9841208e47c082090b8e020c009822b0426117c2bd8f0b095200e42e1931d04d608f475480d91d5a10dc2a080b1097a227c3f688ab0892174c23d426b8106004c11582130472010c16793388413004c738857b1e1608ac25482091e520c2410784d91e2508261078f131ec615ec3038f0b045612a401c84391152212c7cb83090412145c7ad422b802615ec115826b1cbe38e2135c5130026083c78985c30a1639c211ec0130af6145c06c422b9c8e08f478b822b0af610a423b8ec0847b08f4041845f1e0108f6115857b007e556c44f81310fda083c78995ef04723d8c11e8f8704d60ebc764426b841e3c4c7b195ef1f0e020c02087c104e2019447a841d06d6613c795813f076d08f6115857b007e556c44f88ab0fda083c7898239040e020c0208f0b092212f47ce95e5047a551c75e423d9e1615ec248822b007e556c44f88ab0fda12f41b881310472020c3e0823d083a497c04188f506d601941388041017600a4099813f067e3bc211cc0131ce108ae009857b010608ac2ff86031e2e08e4734849b1d2108e61078f13040e0d9c1078f132bda3aea115d5ef00263c2c2bd820f1e2608ac78b8e71107e09ac7b185451d5a) (ReplayFast.packedGroup 6 0x4e262dc77b0846128404192dd18a2129c3bd8c5b15b7020c05e84a125ba1e14bc78041014a117c91e8adb12661ae48f84adb95b60e3ca7085eb143d316e04184a125ba24dc3bd8423219a431cbc7845f1a3124de3bd84230942020c96e8937094e314249bc77b0942020c96e8c510ef6108c250808325ba044462d83010ef624dc22f8fc0926f020c3bd83012216580425092dd1f82227c3f680a50ebe578c94d477b88464dcc250808325ba2b8c6b6995b1ada108c13980832b3e02ec9b995952dfa2b8c6b384a125ba1dec49b90d89aeb115c01449378106128496e8603126e22a44068033218a56ec86a487da1b2436c43e90dc8ef712843bd485b9f3a12f442d4d6d884609cc041959f01764dccaca96fd15c6359c0888d6d094e12547f096b7224d35b621182730106567c05d93732b2a5bf45718d671aea0444b5b80310c0a44646b689369aeb020c21193732dfa09ccacf80bb2b2a2b8c6b38fcb007e58046b6c8a91096150c3304d67b24624cc04184a100820494091845f014a02443c2954b0052073c11f8a1f127e458c8b08627897a032a211c4a101064b741d984a101064b7486f808309424b749b9959515c637fc33684230d1a04447e8911d056a016cbab9182884702ec13980c900820494091845f0122437c8c1911d231a2ff4346802904ce580430284230c4e0eec090889f11fe455c379919c9a3343143af8d1921b9353e96e83b28ef74b747db46b78d6e1dea6a5c4911a7f19d468cc0b5097a3a347ce4cb3871e2b6a62dc3012216314402d82b52f59311e7db8fd506163f225fed0df22ea0c2c8d14ab597fa2ad462383d518b5324e0c2802888eb10142fc895908ea5c5a43ec4bd10f92dde6598cc1254a324a4a2c94516ed3416184904e99c30c2c18690428107198c0958f4b245a09cc4a187b72e1e3384048809b0c9e34143d587ad0fce1f7c1c7841d020214dc1fb80830719341694986e7083a1eec35c96b5072133860958f4b09420294069873099af457486a830b22d933367228f19061a3a6241ac5db10690c1e183830f06064522183d1bd060e451265cc2f505e6177400780ea995332a465f839719d9326e898916d060a457263bc355071931ce816916d061e4572365c6cb24264caa628d13723152dae86b917b1f920b0c5b54beba1ca448cb858fd495df3b5478c83011d312b6e49f813889432b6c1378aef09412ad61e683db18a11286a178adb2a0218540538903296a012c55a92f304de2fac3339933139a1ab442399610cfa203c23693992e4e31cc06e825914ba128416c4c7397fa34142b68c0983ae2de2602cd8f1afe0f546d04bfd87b20f7c1e98d8697ef3b541828f1897d72ad477b8adb030a199c0539501025652d4b888615009627342358be108da52e442386ad0dae17b422c8a930f5614bc2aa4be1aa12648c12c93ce96d7435c8bd8fc922e21804018963a96ab435c88b8fc9124a45ba119c6210465151e8ba90d722de45cc01f849110710d362a3834c96a73b5417e8e989667435417e91309613437c17e913a92fb545c4be83090606431a562d59b15892bd68ae902d061243524dcc6a10d46288c4dc49439286435c817830d22f92bbec69861501ed2b963c786790d592b86ab48f50956b50bc55a93dd014e2b6c137804b0cce591448197110dca1b5c30a972d139a1a4442385ed15561eac5494adb814e2b5e33382da95ab19d4bcb4ad3b07e0aba562ced52a32391255ec69f095212448194abb8bfe17f48c54ab5a85e5404a8780a70cfa199c16d8b1d0d212ace01e9082822b045474a4aaf871a2a643d587bb246d2aaebac82da8ddb579c376976917ad1bb637695de954706940d48fae953325641c64a9592b25082548c235328d2a3630486ac81c3038402081b295171f9cb1f4a898d1217e252dca5b05a12a0eb5480db14fb13fc2a947c18f82621253bcb810ac632e23e0c7c126ad29ce048941894d306cc533c1750471296602481b28c8f0974052940b01fe03f452c864694c74024a5a408d811a02649c5496787921dbc4b34a61817a134a52dc62f094129660b88a58949f151435441ed809207b20abc1a102ad29364b29544948f0814b9e4a439bfe0eca51fc32505a1166634a8598824304841498144946b1d1c52e4a318ede1dcc5574a2d8c5a60fa514c7bf046e155a510c6891541284e0b4802894231dbc1e449ef8f6627ba507cecd01c11ff616980650ff9283606e978715151ff61698f510f7e1ff2500c7990c2227d62a286a693e7037454549ef8d1225624f5c5b124cd27a602080bd15521abc0a2855493cb1f7c37149e386aa0f240e981cf14d5278627c80e893bb101411682352e1e14dca8789ce93b71ae4384492f802e24ba4ebd37d055d273e1e483f6939b1f7c05186e893931ea44e448cbacc60eca11cc8cb0471272e1bc84a0938b190c11396c30bca12824e1c60102a526fe35f831701ea101c4dec6a10fbe1a8c3c789b992b209aa009c343002526de203832b24be01a44bf49a780d20ab24d1c2a5062e03d420383bb05d60ef450f80129107005c44149a1a60611b24cfc0df110906e601e81b893230fdc1dd9420931f0104236494f854a253a4c6c73d32c5262e3ee849a930f0c5c07a8407020209649b9823f0ba20ab450f80df2e1d261683c846293070e546544981a922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a04cb094090f6d04863318120825b437c8c1909b133a6542090c0550bd60484052971128c61bf2090c3ed025a015430484a10dfa037406f825903e6082c3569787108e3a044c3867b030e29cc01481211282128408880d312663f1c86a916522d2445422d922f0845048609686fd01ba0fb402a978701be096425086090d5a29cc014884703e6261c0c3867b1d02081410580c90246118422f81211266196e1a2865a8f1f128408882a901a63f1c86a915f124a445237ec12d07da01541fb860914c62b94740835907910fb61f883f507d9108e211915e87db04b41f693dd00aa1e74531878f0d421b7436f860909425e84a9293ff11ae5c44481847704d626e451d8aa10dfa1614adf992308b224cc12e89e1009a1192499c4a101a644c48b49165222a458c8b084931a7d235e09683ed00aa298cbd087b92a4a4f7425081250246502c230879d155221143c786a10dba1b7c304905b0c9e28ec23a8ef312950fb602a84a13232543c1f689bf26e65494c1c412d80aa04b42f5c6df2c7104b62f580550c12235c4998ae502591ede1c789de825b015412c812d01fa17cc25086df0dba04ac22f923d08c21edc13580a513be1d1c73a8abd2a6924ce02a84a1025617ac46b95ff12660fda49bd03121b20bfc89a49338c122b9405283c90686277a46bc0550c123a022f5c0550f6e04ac36e86df0f3a1e3c23b826b014a117c91e83f100aa1edc36e86df0942235c4ef87470bd626e246bc0550d4204ac230860904e61bac550979480ab0154372464b840a192a43ece651b9521a66cf8b7690b70fdc1a183c8903f00fc15b883880e71804039475f892a032a039c03100e50af615e881e8c970d5c4e7449fa9c254d21a7c72b07ed020e80d8305208501ce161963a80ab198c02a405f94b229d202ac4a101064b7403990e500aa117c250845b00e61964327808300be09c4b27907927ba04047ea97112816127c6b7868726820d3c557449f8942462c30391a30222648c34698bf2c0222a441485c923525b6c84f852503462b3c940405fa6e6192c571808300aa117c25092dd00be1af449984a10f0a5c44b478cb280bf127c02a845b00bd192e02a845b093e648c02f449f822201cc02a845b08be462c7ea91230847181c15a9658819712f4274985f2bc9015691e80730cb2193c250808325ba468c78c878521ca464c02a805f009a11849cc8fd52e22155c11c80cb2d5212f415a919b2246189cafe423984ba54344f0405f80e6128404192dd21ca468c327811123161a3430384a50dd646a49ee92110416061c9e88bea80ab01cc8c984a101064b748728785234648f432786cd022201542308fd52e2200c402e855700be448c31395fd233612f427480cb11ae0674bd7405f9faa216c15a919b0472316cb54405580e6128404192dd21ca468c36681112316580445088d309d212f48cd805f00aa1bac9ee405580e6128404192dd21ca181c088841d27fe2b8c7ea80550ebe58c202fc0732346044436684a101064b7487296011142234c27484bd233622a4406803f26e6448c571805f2f962b6a039c6590c9e128403982710846117cb279079257e4f7494996232fb252d43ef849f07962ad41e282ed069e17e224fc0730942108cb27845f2e221e149ee90790cb2193c24f8d6f26820d3c1c6449f80e61284211964f25261f7c080940b08be5c44a5a87852fb2588c04186bf2bd201c483c864f25ba648c22c88692d4e50a4024989b188e45e484a81a316e5108e039864f0942020c49b842308c2020c02680730176192a211d23d0dd601cc04180bb2dc61b9c3ef842309424b7486f8933051a00ac138864f0d9a044443e8fb7024a048c20e88831ace127c4cf8ab4884701cc32784a10106108c49bd3dd030d1d7e15f8138884701cc211808301761184041804d0c97193c250862701d1108e91e86eb00e60c2c211849f08c9189eb118186893f020c05d96e3126648f4146802b04e2193c25081250246107447a8883014a359c3c294e1133e4cfc21483f722e2189c8b9442380e6193c232808301765b8c499828d005609c425092dd00820494091841d11ea220cbec86e717fa268c4cf87df07ed01ce32c84a101064b74211804d08c2116c91e80730ebe4e6424f95fd017a47c424482590be2192c097449f893e125425595a92209127e881849f2b52441a3afc9370106196421184610942116c039875f25ba431c3c297110ce2155c68c939b2bfa5434a9a49378106108c250845b00e6353c3afd37309424b74366811115c6437486f90c521b6125442d40738942108c041804d25ba0c043af8073076648442558495227a44e43bdc20b279d01ce0418423009a19643af93990942116c230937325ba09cc05d8ae301d21e14b88954b00e65434014877b126e125488d82b52d5124de8fd8a828ef73f3c24a8fd08ebf1dec18084230942116c230808325ba1b3408887852e22155c49b83b322161d7c15a885b04725aa489c8c5baa1a57f249bc42308c2116cb8887850aae1dec185808326e61b34088827301762b8c62d893722e245cc42d9116926f0134b2e81ff040a24da62dd6b722391dee21184a108b61184041937325ba1b34088877a926f38eca9a477b9f7e5e3c7e88fcd15c6216c7e7442398b6128404192dd126e1dec2118111218a314402d97ad0572) (ReplayFast.packedGroup 6 0x135468e48a797262e6c5ce8ba30fb60954b8d858f29c91e7e3da879e90df2e6c26a8b9c8e932ea42d08b9a89434e7444892cf094215b43a48b92894333c467d828f094120565d483d1172d203e0b2817700511e3e5d483dd16cd1d265ce894b1729196e32d874921f20afc7ef474985820b147dd465ba37643ac1618fd68c8b1ecc510434da9c21b1a15ac2b5069a156c69742b5856a34a2313c17102c200a22fdc5611911151ebe38d0f072633ea285c561317a3222274c4e91a1e0e7c5d344e987420e945cc44a199e24ed4691434f950e0d3a23dcd0f1a7230dc69984f1127111266408b7b072a31f2211c6b90d76045a11cc71f04710de60158378869b159c15ac5611a4908e63868a3881af2e6c2b48d14819700dc36340559736158c68b403780aa128401b80738c2a5c6201bc03700aa032c3ef8073030a240c06b82198dba193c2628a3a806f0d3406587df00e64bcc0c280550942029401b8b5301ae1b74331864f1372108a06bc9cd019500de1a693dd006e0494039805501ae1b74230841d08be0864716850a81970154274854712065c44a5a86df0c1200dc03992f3030a1284331864f0892543c40780cb16122ad412c80dd01be189c23d86ad180a00a433d82b50bf652e411c81670846221c294865a8bf717ec17e90d921b643746a590c48bf744d42489138856b015427486df0a8e240c304803700e64bcca5a864f0892543c40780cb156a1ab433d971108f6037c0c280dd00520964a0a8c050942189c331845b08b22114caa8207312a1e3a065c055006e01cc27486090a8e1b7c32784492a1e198c481971109421b3408890d71f9244cc8ba85fb247a45c4716917301961244249818722de45e488b94b9047214a415a85532d5117ee22d964f16a9151e274834d27ba107401b805508c2048c09280410dba1b7c304807325e60244331864f08be0864716850b16a6061474386ad0cf21514b0d8ab5141a14dc3a4450ba26645bc8ba911722e2352c8b944e989d200dc039805509422724a5a850b0cfa543c99f937310e20f14233834320f1142e27489032e2252d44e4803700e64bcc0c2805509421b3408893dd2e960f1c2858ab504b2037406f847b108e5054014846b3266116423686132ebe4e62285d0d71f922dac30080312c9e0af488b44e989d20d3601b812500e60154a87834d26e513a6048803727ba249406b80371392010403992f309d2586c55a44e981ae024405280373266048c092807325e6061402a84a1139e3a1c00a8423927e2cca06bc0732e964f740488037124a01cc86b8601006e45d4c9980550d9a445c9e386210c8a241c3f680d7247a45c47168f9d22e5035e03990d70c021b34322890f114e3bdc04880a5006e048c0928185094211748b7854713d200fcaad8513041d00de09580370fbe0154562807325e6061425096c5139a1b74331864f1372035a01bc05500e625f433e8a8d006d035e49f8af4806f01cc02a897d0cfa1ab4309846300aa3a1c423807312fa19f43569933139257fcb87809b01225b1401b8ac525e6061425080150846035cb2781010a6e2ad41e282eb1481035e02a937332ea514201bc055006e1f7c039902f158a0614b6291752e1e035c36e84610cc6193c22f916f1476142c254953481af273401bc07321ae40bc01b805512fa19f435688470bf6184c304916f205e1b34088993322ea5c3c254993f1152228440a88d309d212ec3759173016212f406b917103b221bcb5385c922f12a0e802830321a1147618482fd204d00d628e8034910f0614443821094fb0f341ec8c48939f037406f89ce94c718443934a59a08643ac17f914493bb453482c82ff21ed00260048292939f101450f8029047e051c1c849bf91ba118a4d1c1d130d103ee07d95a2933f447c8cf913d232e461c6a5918e930f32fc1cc8d7092df3a1c00a45eb996e0e54651412199c6158c5c8407380aa17ac09080731d0e5e1c00ac6110029252e14793b48c970fdc08ac343284101ce039870300aa0454090864b2d2e2b92325c121022a01cc02a85eb0256252c0648231080608dcacd864b07ee0a4ca8694b892970154b88893388da08e6a5c804d04710c7e636831e91af235c60f859b1841235e2cf974e847b08f4aa9407380e6045409088d7080a04acc9994b52e2221c436b838f124b015425097b5030e65cc37448d7822a048423640d3802e1162039c4a101a6045409086cd02223f1c8b590d50c0200c403982bd22c241e488a48378a1660fc2fc481fa28e413417f90f08327064c53e47b79e3e4734254904a8ef7332c5c1856519891bf635f97ec87db40b48b2916b22be418441b9114822b02941f68a630242272409181250082015425086cd01221bf422e8613247a38b42f59787108e25bc35693dd0bda1ae40c38a93289a1ec411f87b701a641848b2911522d643548b191610c02045237ec0550dfa0fb40488a630242272409181250082015425086cd289a1ba43d887df047e5e1c42387b701a64d248b2911522d643548af8621103e124425291630ef645a23dbca1f0a6e57a41fb834313b90fb602a83ed0dfb1ae4c4185eb824227321f6c05502421284c99970f289a1ba43ef96c50c220fb2211c0550c26128406989df2692108c8169061018a46fcb5e442380aa12844ef934926e636321f6c8470d5a)) (q (ReplayFast.packedGroup 6 0x28f63728baf0f0a2b6c04f864f17c24ee495e8a3d11ea2a4409f942097c31b9422f85951e96250c3c2949508c2198c5f54961949659dc4b04baf95b61c0c3728be108be1e1456d94951e9611843318b55184248b442b45fba45a50345d785470bf6323a610c6e5083a118422f86630f0a2b8c45bcb55281a367c45b4be18dca1e1456d89a517c1306e86c918b061a40c25fed083213e0c347f44beb9182215a5f0c0950c9e00dc0008b9511ea2f7ec89815f0c952b6e01b8adb17530104ae880aa95b71b947a5846108be198c3c28adb12862ea45ef8be128e92f7e37286630d9a13a45aa8bafa1aa40b48b6915f17be44c2274c4e92fad2ea6372846108be198c5d48ae3175d2f7e303960125064a225d7d01d0f0a2ebc3f392bb044a25e256dc6e51e962f7c916846108be198c3c28adb0fce4aec5f0c2250aae1b1a56dd22d0dca198c363969129c2144cbd58ada97bf1b94230845f0cc62ea45718baf0fce0f8cb9a86e697531b94230845f0cb2193c3318785006e26945d48d6f175f407482d88b69753000417685f90e221be42a88dee97472e8c25391c69747472c24891ce951336e426e8b4494572a2451548b7a05a45948af916122da22dc8b14b9da1b6437486290df1a7e431a2cdc0370002166a5cbd119056643625cad2690c47188c54841058df604124e7d29d139d2dee6db839b1ae12dde258919e96d71f4c3e68db6943f0e34b7f8a1e95332a64138838896ab2d5481e93cd20692d565aa9183096a468a5aac4af0952462a56dd7ff22be3ca486a4a4194824592544ca89094a12ac8e24aaf802e0aaa555ccdb196e0e8c5c34a79adfe29e214acbdf179a2ebc14a8bd89513473c8e084b1239929068b684a722bd252e3db894b095a411251dd6a901b6552c2aa84572cd928ae8e891c3094e47320a3c147047d288e01582b91c2917ae2f58b868c9b193408b49cf97ae0e4c5df49cd80560acc74c49b99e3212d47224987873e0e4c5e149839b8a15846e549798aae54d2453d16522be12a48164815914e20524a5c7b7238524ce82584972391240e4c38be491a7260c5c848a799560f741e78cb0902b309c60d8c1c8e9352d41e3464786920f022fac34b0785175e357855489431284988458389f6160a2cdca39151111361278bd6872331c4c56859d0b3e31a2011c7cd0046172a046c5a10b363792039c73d302900de0398667006d01ce2fa808c806f01cc01b89ed0c8e02320f6c735031e117c0da41878e76658a046c187139a0232065c6a30fbe28ec511947e811b061c492808d26e60404b688073006e1b9474388470bae032c14c967e8197023401b80cb2d2211b4053844c811b02340c3c92500e600dc333967e811b1d24c998391051a00ac138892531c6061c05382a1053e5c4416d812b1556012c1a2834317c218cc0f69711124a638c01b80cb2d225a9ca7780d911a63f8c0d4808c830f1b941c888150256211c0c348158dca0e4442394088e930e44372828d00561d240539711025652d442386d7055d1d2642382a887235c0449283908bef25e413545f5814a5c4448196c512661b9227ec4050fbe26e4373447b902a2e620f6d933006e07b401b80cb2d2253bc2aa84eb0ada11ea1c8c073006e59fa0f6cb99102a1d22046c8a7173101ce158839104ba17d4039894b135a13f4317808d24ee17440f681288ba3644c12e85d10bee0aaa27ec5f505620e44039894b31c613f401b88352ca6151a41ac54321a90236138807307220ac4c1c800d002e006404641058df20532039c5f5072209741588073047a273c0829569031a49dc1ad838c820b0ac42fa839104ba20d49ee86bf0202509496d95e90096041241ac2a9106a0a9a082c10501d1273e9a389ce941b5edc7db494ba5ba4b94b1e894a939f58f499c894b809e4d9a2fac0a5072112863d989788723249425083910fbe101405186e90dce252c32785f51371252e3ef80370dd21b9c91b864f0d4228ac2b696dc8c67037406f802887230e444a598e30c65252e250892508b65384065463392960e4432c8633141a273a510cd6f2daa4d02506d62327ba5b4401b892509d21284065969108ca616ca6196cd0dd60bb43468d1f1a12363c4698c332551273e4a587850722193c31997110256128420294b50dae0ac4155838e929724941c886590942101436f86ad0a8a1d1c06548579a3a158468b47afa306437c4228f288c6712844928391006e117c1a6439185620e44372812b268e4e94235846d10e2593a1c8c6e5108e27fc1c882b128121b94cb0863310ad1e3e3c78b9887231b94492809b012264cc2508405006e18cc4a5970f2bfe52a4cba83910bf248ec1a2867b0f5d252e0928123139e27840cc86c68c67184437244a1b1c613f42508037173215b468744fd8cc61f8c37286e90d721aec30889ff156e1ab2250c94b141a18cc01b80cb30b65a44250864f0fbe5b44080929309fa28ea250c86f094118ce3ef82b1163a18cc0394a0d9296198c4e649e9af7a457a4a5c925006e21bc15886c72d22616c250844dada204049b990792d0e113432c864f157e24e6b3c87850aad1136b4381012da21b9423188470bad04162ed85dd020a59e422682f880e70ac4372807320c12496331880090df0e7c1c98b948e931d2443792a891a7234c2b6886e921f0f3c68348d39a46) (q (ReplayFast.packedGroup 6 0x1d3c43c94fb31165c3c97f826107c6593c060964d245a323a43cc71d0fca636cc9390792c9a083a241c46300ce0becb5c82ff808a0d8cc9d409b8b720becb5c8beb129e2f14048809b01c20bfc22f986b085f2fe46d2839f2cc50bfe23196b917d61d2cb8789b5145e10bc83c8879324a0bfc0818851090652ca217c73d085e11d4cac964e978b16e468b4b99a2da4594368916a95ab084c107839f0726156c5e24a2f8e3a118c6248116939f546c375494f85f6343c5f596b9129e345a437c86f19ea0e645cc494f941e0bec0708ad5141e0bec0708af5196a273c91689430e2e0fdccc28343032a28bc4a78e6295ab2bd465a922d12860fa46b782f3099e2b5268bc2fb20b65ae2687c0451e96341ec2b80aa99e31cec045954b2e1e283a660c6d12fea439265ac8771a352fae2828bea930b23d44c24cb3a51a5752658c2fb1286599a655c6d12ff1328604c86c703265a4264fd22d2ccd31b6571922c922b583448a42438bce090a4f3cb8519420e5465a498796fe0f445c845eb8bd6261c6b58399043d1bce2ff86f33155266e4e78c9e8f93266c3e489e72e49316e5a284e71b91312622a863920c2083a56ac3ed073e2fe249bc7170d5521e6b31929d17f10bee17d871715a90bfe8308c5b189231b4224893705fe21e47f990c5297e64fa651c44f041d01ee26d807a98e315b45b742fb81c20becb6c86aa98db40ec87196e11229316e2f98bea9893049c45b4c47acfa655c273967c9867294c2684c21948a0cba5f5d0df2f7a460a5f0d0d704fe45ba5d7d6d717492da62f997e12cfd2bd666484e716212b9626e8dbe95bf319426d8c5c95b7319431f8c66949f18443c88a4e95ab03843554abf973a5ef48bf91812232460c69f9134922b4624bde90e28ce715946e242fb81c219cc17d93572e1e28b4a9a4857a2ca457c88a91612262352c8b142fb95a20384339846105f624fc507891522bd0bee070867326ae18bc316862b08c2632c30496fb071e0e2c11a970f06860cbc2688a0f05f6416c24588568ef75c3c93595348ce72b44339432daaf20194abb8101065919ce3bd80e10ce62afc83096bc957f55e40329577269204042ed8e79065919ce339877b957e4c0c55f804701560184032806301c241843bd893f15a900d68b3902d22c645a401a909295ab33246658b83162245942b284df198a1b6c660477b808e02ac03296570ef52afe50780e120b6457c5688915a1aa5ef457a8915024d2af6a70927b2d9a56aa55cc0a31231127e22e849e9563346c641863f1a3919ce07086ab01462b4420296bd2a6a599ca70874708ba2464a9a97f932221ef44ab8bf90c7e15ac8c490e3207619cc8bd4855844a0832321c64310a92a7e1ec8b6894db135c56f44c789b6131a3b4c2270ed1292e4dd8abe947b26ec55c49db830a2a7a35dc6bb13b5271619189c4921300dc484436f8b460dba005c6fb001528eeab78ab094671d1c5364a23937628ca3b7ca231de517d63b785f4939b273477949e989be4f5a4ddd6d10001143e2bf85290bba123400f85df0a1d25ce0508097014e0004014496f8d461a8401b80010bf10de61468378906f39f4045473389aa639234ec3db282d17ee12995628b2b0c3434e44f187ae514a23ad6ff1495038601b8a0f2c32038217fc93704fe5f9417f89ba8847108c26e8dc10ada2f9a211caf10ada2d2a1f6c973166d038612d993301c22b4401b8a0f00020fb402389250156018c032906114750fb612d993301c22b4401b8a0f00020fb420087e7289a151435e86bb0dfa5d548308423156e25ba211c69f2d790fb612d80e115a200dc50780010d9a11d435e86fd2eaa0fb434f842320b511d612d80e115a200dc50780010d9a1ba43ef87e3108e118c03384750d3e416c1f682ad2a6a599c93e81271dbe2bd223ac8471cea659c4b1425b806e283cb0c803708be038436f84752576089c987825b044a088cc73840108c2193c33186dd0c122b4450780011cea2b9434f85950bda19f43508abf083a54d4b5e94290b7e17ec4cf8b73074a13c22cac8372a6911d601b846108be193c33180e10dba1824507800108ea416c2ca849f11ea3bcca9a80cb0d5a19f442b459588be193c33186dd0c121b7c01b80011cea635433d930f0b2a1db411d87330bee1b1a23ac64f0cc61b7430486df006e000434f8e750cf6165423a893f114d22de4f490d48d3f2af434f9195093a40d21a3c34706d1215e824916122ca458c88a8d3f226117ee86a902d22be45848b2913122c602bc56a42a5a4fa0a94a6740e190ae1f7c94986e70bf65bf4372845f0f0a2b6ca4a80950cc600dc000865914721bf47a58461281a038405e868d26aa2f822fdc6e508be1e1456d866310ae1f7c37386fd25263d2c23086cd26aa2d54a4a88b715c617ea507c00f2611215e50786e510ae117c3c28adb292a025404f8f4b0cb2193c33197d9006e28f407080bd0b3648445d742b582ea0ad2070c00101c253c251ec0010176498c070ca4901c1283e3728a3d083a215c22f878515b6525404f8f4b08c219643278663006e1e14bec8a0f281a02ec05e859b0e0602f405d868d17c32ebc6cf8138975f1c4415a4a3d90ae2b6c04f80370d7e64da42bc6e508be1e1456d94951e9611843318baf128628f420e885715c61e1436698e716aa17ea42bd01d10ad) (ReplayFast.packedGroup 6 0x51eb27827109f208fc0a48028828b10bc0a3814500c632cc0918125012211740208491030a0fbcbd04491aa4e13bc01b849089df18cc1f78a8702ca63fa248c6ab260657f407484cd01761244465967e89231aacbf08491198246aca859199092a599a248cbf90ada53fa217c14704e2051420080631966049404892bb2a4e1eac2178063024611749818125008253842b284910052050c50f4491806e02ecb5486c71bf6542c1d981390da25552217d2ff2aed05160318cb30246051c22e8145006e4c0c830842f127e45ac8b29161222a13bc248916c89df1b447599671120e14fc6c9449184561334b31442fa9c24c0c83096a8828b09c468b80631966048c0928091006e051c0209303085e24fcabb832d269245ac86a886f0176179430e86010052219417c91f1028a050c8b683ab22c6459c2779150885f018c6598123028e117413880910082345c29b95fd099a5384981803701d202ec24886c7076610bc09c4491806e184c5f586a888971a5c6fd42918f7627ba0cccc492a69051e0cc806319e202440a387c92aee048c092803709221004a93988b089604ec1b09061111a6314148488d80c600dc55486ab1211124649f84908f93048c092840708962b92248c06302460494779915f08960cb4248826f030a27fc102888d05211246031812502463bcc09d844b22ca45ac01b80410c662aa40bf91630a2612446878ab1268e0d8464d419999e2051c0cc92ff2c72622c3d583570f920e2a0ccc93100c633c40928123080a024401b80410a6e06646788063008204940918147080a04ec048853702fe00dc5174919ac820e6467d4885807a4e3a1c2c4d51a41051e6788063070a4bfca93988b0aca0d8c0a3957720c2221405e89098d1a5af2442c38500c655447cf429193da28144c989f1073a04e20a3d88b06b24bfc1f19595052264ac23141438286051a2b2c0370d550e16678809100c600dc2b28919070a24fc44289fc9203313448097c8910b45748b2915f110a01049a393cf21aa458c30884911022242445b9061166655dc05d8f6706922a3a1c2cd1700c6049401b8041070a27f60c2806300821ee40748aa901761a3482d916b19362ac21c2c185006e4d1c1b48345005213e41c2807a9233345c67880910aca018c01b89fd127e45ac8af9165111a45b45208caa911b459401b8041268e4f3c86a91631022418419693492dce18dc48c888c93fb33c4048856500c6049401b89fd0333345c03180410f722784bd08aa903321a3456a905b173127f668b8063024a01049a3803713c21aac55c838526b915960318123024a010406e8d170aca06140148a87047e050c442c5b906d1159603180410246345c06e8125006e0fd41f486ab110a27f42b2893f22d645948b686d12c291596b2b85650a6d27f62dc9060910b09c444285370bca0be41964565940a264c2b289fc9a2f101449f8ef29a1f4184683c33b21a933c603180411a0d32ce5d4806299631dac23b49b58ac63552208d227082226d424c9046993f18442a2878b0d4d2da666e85691721121e33f8486969357dc2f6990295cb0cb4b144ad597de37442b28dda833f2b54818819f230d2b5656a84b1096640f256ad1a9096a40e2507d0ff221240022dec709156e16f24e7d15f0a4a424a4aaccb32c0119fe33f89548d8b19fc362870891a75d54469497f808e63c243cd2d315ca2d223bdc4e309c22c5a24dc49b12fd0dc61b889190309128e2178856869b632cbcf40e195e2139c5f7407b949e1aaa031c77b260603843bd845d00c65c3c0458ad500f60d340628878869b03843bd845d00c65c3c0458ad500f6011c1a693990bba128ca8d848a869b1c74070407b95aa125c03d40e1869a01ec56a80e1092d0d36981877a81c32b543bd845d08c201ec070834d139e48b4b1384e116d10d360318ad50ef611744e7922d069a0cb24e7c9cf15c5018e3bd8047141e01ec22e846115aa02ac0328063000233c4981849732a62f14251c5dd087e0bdc9168ba0892f128c64f84972079327e25784952065128e81a91950946468a031c77b008e02ac030806500c6117423080e1193e4c0cc3f90610f8a5aa224bc4972335327e30d843f2cd2036c6f797e10db64b4a624c4f309ca37ea5f5c5e532c250225e2c71d30fd2b563bd845d08c2184cc3f80e1145f1c8c35549b5a44e41124bcc6eb2459253e8f2907503ba42ea48ac39f07262f2a477d6a51bdd234e477826a90df65eca8d47c9ac9e118a3bdc07b16aa01ec07085798d56127c3cb8f8a893f19ecc79444991a6240a20cc86f089103063a2940880f701ec06082ff8e361c74abf42fb95aa17aa060c07b08c25af424f80c126064182060c04700ca1dec055409b86aa1b2a03dc09b0f5a1eec17d807b2c724aec0608001044a18a422f8d0f0aae0bfc38e811717421a04916407b88323d2c04d894f2e1e10643dd82fb01c25ae403d845f0aae2fac3e481e9085d01eeb5c80e1127e117cc6b94e117d61b2403d8dfa883316e404d96551a2d026e04d80c11e96026c060845f083258e4aa4970f0f5625e220cc2fb0136030422f8001141e0bfc329865d0fca107c20c8225044e0f8c04588790af223d4afa4879a45a120e38e8ba085ff283c17d80c101c2632c64f82f907c632c2060c2fb01c2118c033848305fe118c2008beb122a)))) (q (q (ReplayFast.packedGroup 6 0x5f6288817d009d1446c548532890b12142888d0521e516662cc93168bd708bc198459986ce013c2cc823c8937196c40f849b05863fdc18190c88b3314cc98b414382860d4a2c9d64f08c914ce1b28cd7038724dc0e144b9847a013a242c51119c2634209dc13b2dd50dc6391878b0f2217dc6f741c38d4e013a0bec36704790556b718558809f013c06d8723009e070c5c7817d32de036c2898b910d2a5af435584e10b421e9c5b2817b02aa1d3c9de8fe72182164c0444155a3a63f748e890ab0c7a14d40aa91c48387013ccb780db2d5215b425c8ced03861a54b5e86ab090a0dc44b244b98e46036a242c4e10d2e168c56580d5188a1acc35a88f319a63264462844f249611bc25c41c3849e15b4027996f01b633b434a96bd0d5630345648fdd11e61e940d1891d2156070c1b8c17b184905f602780db02fa0dc4391996f01b65aa45c898c73196182c3358aa1157a18b49ad85512a6224fc11684eb0a5614cc5c5997f0b322d921b8c04f32de0d34b5e869709c2473a0bec63b009e65bc06d856d049e05f40d481a5069a5af434b84e11f661b540bd8927184a23e42d1984682fb013cc6398cb02fa65ba154d81d258653020bec0db2d520d34b5e86970a263f740d190ab02fa4b94879833b238a183422d85310e59013e027837105521c7438b820f16d21cec34a87570fca12145c38b810b3a104c1ed8a0a890b1c5c38e8b690ad206a40d285eb090a32da154c2a906e31c7488042a98e2e1aacb2d863b009e1d2c1b881110d3a2e0c5c884e105523f94494808911362024209887f07511a760d48fd486e3596c34e8fe506e206a49de8b830b422e4234ec4e115e9121693e989b07b60d7c7d8404f809e1c7438b820f22021cec3ab87e516d21a74bf34371962e2bac5888697049e1b5449388f90e2e303458d404f809e04441b88b8315ea5e2444685691fb262842328cc3034614c4853437182222422027c6530cba18ec027845b10aa12145c68371170512162b1856910ca0dc48808a0319be110446598a10116121466885292c7a4b649028ce486e31a5c27086d5239e3d0c49486ab2df20dc444d95270e764e7453b486599925e244fc8cc30e76628446587172a6214a4be883732399215658b8aeb16221a5c2708563239e3d0c58a86ab2df21cec1b8404f8c761194498888d009e2e3434b84e10daa473c49486ab1136549c9ce8b80809f119432e8563009e337c22787172cc65854432404f8ad21a5c27088551fb20cec0d1804e911b3324bc4888d0e2e13ba498cb1715d62c442b18697111a2c52484c77b22c9013e87690a7009e03aa465c1e930d5223622787172fa2219635591ce90ab47048e29663255a5be4433483382fa284a3e4d8bd25651f0601b96a901b62bac3db8b8509ba45923dbc037000252bc35e844f09a2064c2328107088200a2353c6a726ad1e5637d8a448e03294c433469da73a224c48e83db0d3a1724a9d46f3a0f259e40454637a4f641e42a885530c6e59e2353c62f10691a3e44d841285531a5436a4197b17a0a9cb2782a9032e60fa319cbc70d2a2f2a2c3c1012d8514de3f293868a23410c875830d237913beb2d96148947252c3db91c089373ee47eb83091f51124652984ca87af139c58c437b87860f141758700832306446c283d71b6d009e85e837b0a46009a1f7d08107dd10be27184d51671107e27184f287df419c90084af20c90cb66a38b2886031514347425b8e76028c3ee8a8504d5080e6d38d451b6620cc6c241f7a5be37c20dfcffb141d06466278c58828b0354189412597ba15845f14091845a2152031c20303ee08fa010c14500c6096c22f84610c76010403a92dd065a0fbc092809104e609c4010818511f606fc3aa8753257629e45008191139e10646288525211e420c180909e837f06141029866832303d454089fb02b62952092c23b0f8608dc0158efb2b3e13440458ba11e123bfc76a8aef1a9638b4781409180c604946598091028a0cb43aa875300c606fc1f786530cba117c2308041022e1c5c385867f1866107c00f954b02764aec0a2832d0a2223d403183ef0cba4b7412d845f08c204b40c884a2883f01040148633017665642e0841d0b0e0c7c4cf43ef8e3a0cb2092c12517510fa6c6586090f821e5435341bf845e048c0df432d80c632cc091832d028a096cc63824331964b7422f84612f3e182c6108c331bfe47c43468b9d157e5af4ba88bf912ae0e9442b432d828a096c0a3c60b26bd051603181451966049420f8147028a1174196417f8da246a20a3c0631966048c09281450e9601041f4871d028e05fcbc9976702763c340158efb1e2a3bbc3798ef2828f05146598063006e051c38e84630e364b6c830812d041e595c2278ecf139e329426d89e687d316e403180411966024406e83e9028a051c830871d006e118c0968ca32cc50fa6710816519250cb638d8bc4842f07fc0f9823e828f0514031804100ca02ac092841f028d064673c868d06ed051e0a28063008201940558123024a55e4b2a9315028e55dc1969349140e57a42f2814305f2073c1e2806300820fa458741498a82085a0a3c14500ca5954abc931509361f7403180410156048c0a384632606049413885370a2200a405c80bb09f2216c1c088bf06d1051e091812500ca55e402090792c9e051c0c89655140d) (q (ReplayFast.packedGroup 6 0x1560e1801301ae4b749818b5500a9035e0e181c1002609b4b69876f0e76004c96e930304de194c3aa81170cfe407406b426d8e3a07020e1c1c10386004c241421782164ffa104d0df1fa20afc8b241c38382194c0098209060e070a104c1c10cba194c10482712b96065c379863724fa0a94361871d0e0a1db419c42098026070e27a871d2da5070600986c72d220704c6598c703864c0c96e92e50c1e003c3358aa10c5a54c4b33848d2039070e0e080132cfe051c27a41c1802659fc363864f03824c0c22d84f529c224e20e0c46500261964327967f0ede5a44363844f0f0a070496e92e5001e599cbff901d09d21f9c46941c1889e00dc00981c12c9e18dc4d284e9116e14ac51541c1acae20d48fd891903822e9a0aac7f10da2192206dc4770bf1013e364804e813700dc073404f821a0cc2009c0131342004c0aa823d2d52036c02786370a5e11b203ccaa3262d013e009823d02aa013c06d96a9006e0004b2b807901ce1b9404d843f0e463a1c3568a390cfa51344ef409b802611b203ec33b1f6d01e6aa8817b127e44547e390d5262e11cc8b5406d92664732009c155009e004c98192dd00f201b43278def006e00041b187110d96618c34f953480db01e400992e5001a62a496e860f26060554027806d125618bc9b693ff0c6e49f40be809a80db595c1b1806d31ce24fc4e7407980264b94007860f26060554027807900fa193c6f787112682082203ec04f02aa004c03c922b25ca003cc5492dd26060d8c1ae806d12da0e2411a95f480f301e4c87936c80f362a496e93032cae01e44e7806c80f3595c1cc893f12a632e2036c36306ba639c49f915f22a24c5c84988a707fd004e0aa804f006e000430582f9051a18bc015807900fa37bc0098711077e17e433e806d0e6101f6146802b0c1618bc31b87c902fa1cc44a1989b05f501e617c828d0056182c0aa862f009e00dc00081c32d5237bc279922b0e2228e42fc8323070e0dac03c86df042e119441e8871155d01e609c92112f1e0d941ac81a9057e01f403c992b2106434c86390db04da04d42128159104204c43f582e106790e1e3179906864700dc31780bb268220f4104c46526f6593c970820883870a34015862f0c1618dc3e486bf02fa070c908925f313660ea0e1c60b006e000431786370df217e4146802b0f9205f49a086850646190c0e195ab076e1d1c41798388387144c0e1852f070e1a3482d4387a1aa335c98b90930a66457a17cc60b02aa013c01b800109ea5aa406d864f2cae1c442fc838705f2036c39182dd0cfa1cc44a1893f06ca1f9c9d183e315462e3c5b28b9116fe54bc278438782aa13d4b549657009e036c0e18387127e02ec599915d06ca4c5c3e04387acae00dc28981c3107a24fc41a8d0722bd085e9bd964f30a60434267867f07060e1c0738435042e0da20e0c3a507362bb426e8bc082fb1afc01b80010dbe05f448f406d8cfa1a1c4d2849720b5004e3278659006e000495982ab002e01b4b6785f9077e3634179868512865c0c0e083bd04c6004a1dfc0370be60ec620f95348733595c9349887127d0bee4d2893e85f300dc3db820f962617ca0e1c037151505f635f86df0cf219f42a28747136d055602781550e3a070c1b1817d1ea21cec39e98e705f5070e38e804f038605f6331804e82ab013c779817d26060d8c0aa846d0fc600dc00087530c9a15141ba808282fb013c38e817d03873d4439d823d041d05f6027803700023bcc3f187530c9a15141ba8138824f0f6c1e68bd4809f013c4d084b9009f049c027863b02fa070cc6582430c164d7c335862b090a0ec497292dd31520d74007838b127e126c39186cb07320be417b98810b1a4bfc1df869507d231e42b681a51f422d8a1dfca4d16e60efa1f4c69507d1126e6f7987b145a089497d43b1809e049c0e1860b26be0ec2242c60b26be0d8c1d843e98c660e6c60a439987d215b41cc8d7c87d330441cd8bc6877f29349de8af907362bb20e1c127009e070c96e83b10e16182c0be83bf030a070c96e804f0ede18bc2fc837524210efe0e192dd02fa049c027876f076209c4317836506b21c7438b811715460dd4bc7992b057e0c1c8728c070d2a4b7c60541c382fa013c3b781c3030a1b2c38583e88763150c50641c386c605f40e186290c161c2c91682730d0217e21b8d7172565070e027817d0ede194c916827306721a1408b417d809e1dbc1df834c824f013c0e18127047a055630c92da824f0ec40e1812702fa1664242930302aa126c4e783708a231e4c135449b8bfe180c8e943b1809e049c0e1846d0c224c0c3558e790e4652e424d4371a126457481681dd0761070e093817d0b32013c3b7860b03860dc498192e525ba0d74007808302aa1444c6582430cd60be4315862d310223bc28997ff212645441ffc13507fd14461ba870b030a33e21b8c1c3024e335a0e1c60b024e0614027876f03860efcc6597d506e262121dfc60b0ea61d5438b89f482ab41148d9830f2389049e1b184b906c6013c3b78511024e02ec1df815510690efec65933f07c60efc31ec60b0cd5049e09381388b8b1a5460a4511824e1cc21f4ccf906eb1a043428338824f0d8c304804f06ea05f42cc81270ede0fa4288915f2126273c86a85338b8a0d648a845118e3a52e2183d4e10de5020e1838083209d) (ReplayFast.packedGroup 6 0x1cfc0694485806e000432844839af60e546d64473873a0e8c6b544699a120e5467b444987b62de20a3c739028d10e605b8a60886b21646208b6d073a3162217c6bd30a510961ef83d911750cc61988425096612d48e84425a09e12c4825441f93c60fda1ffc8d907b60ffa20ccd1309ba2c7a1ffcb41079a2cd21f6cc052c390fa628195b6877f10e446f8838877b094c1248ae8876f004c33382d88753302c2b08c14824f049c5f283d517990e9643e85690ace2fc21ccc70d0e3e17e2198d1c5238612dc822432395563fe410f83a51b590bee262987a856b10bc1f641d797464714bfd91c08323075c2b6819083af075c6048be5079e2f520c8cc4f03210a963cb86aa8547151cbed425dac563232120c36318e506d61d484312521065e48189150891062e3069398822712648cd405596664572016ccd712be326a009c11300aa00b400981b3153a11b2089d6e90025015600981b302da004c0d983650026065c9978113036a4c1c151802d262a06cc1af83c906ce01540c2818b191a305c6408c7f079e06ac64141b5802606cc1b28013032e4cbc089800103660d9c02a818b0e2e09020c5d2110316250a0cbc01303660d9402a80130366065c0da81c386ce48420cbc013030a01540d9818b032e06d664781750ace321a0cbc3671285062e06b81b3038602ec12e805e82d7097ca3a4113805a1b92065c18f29c260fc156402d8026044cb4780130196065c016811302fa01540d98001056a062c0b58001056a1a2cc54863b036a0d944be41b5991a2c2c60b93bd0b46320a0c5c0010c12039c12b805f2df2614a089c02d032e032c00981b302fa035c02a818b265e509400082b5022605ae12b816b036a4ab4537411380020ad4623868b315218ec2f98c8d1616321464082a5182e4ef40f18112856b182433e956b14fe1f7464f8477156d062e00980d7271600b400981b302fa035c98380e704ae20fc0b781b52972062c107c3e708c900b60cb80cb002606ccc54863b01ae0154983820f265e00b49db82b5284a48b46468b0b190231ec27382530d6a1084a5189271252162c40e889b2c124fa41e581e32956305a17cc16d01cd00b600980cb265e083c0cb81b3315218ec06b8055056a50949168c47191a2c2c6428c81054a1f5c12986b301e24f54c0d92ed005a1b6491889271252233c44d89e927d2386440398fc856b004c06b938b0026083c0d998a902fa035c02a930701ce20fc0b7820524220ad2152cc8d1616131c642420f8196004c0d980d700aa09cc10782a303860a9412b816f02d629d4062865d27324074170ccc50ab6330a15acc890ab6321a152c0cb0cba004c0d980d70546070c065932f032e09ccc548055054a0ad4571868729b229fc3178ab70482250c325886e856b004c0d98055032e0a8c06b81c3054a62a4c39901d15ea0ad2152c6eb05490ad628290df248e460a152cc473152141424b8c82841f032c009817d031e083a120cc81191a2c2c60b98491921083e139865d06ea20da0cbc663019505f611482370369051e3d987370b35032e0cb834d002606cc02a8a67006e051c0be801301ae00040cb86dd0d1606ccc548055260e063c9638a2d048208a412b80cb0db6039c54686790cf650a41078c81182e324464580d907ba3e620cbc19702fa004c0d998a901ae01549dc82a5056a48b42858c8e856b004c152922301350a9601b814702fa004c36681b33152015453392c7054a095c9168c17191e320463e8b0b072e45b486a902d2262033c3388594854b004c01b9689258d0a8e13980d70366509494c8049017628720bec17d032d09b63bd8af4832f004c0cb93710c7905f60be8196838709cc02480bb2b3e287421a419780aa29a4009417d8cb2193c01b8273028e004c0d980d700aa4b1c11482572996070c0be9657317a1d1c15181968387196432782730cfa1b7c36e85f909b212820bec18f0db60b743c2855708b641e4460926910d1051e00981b300aa4b2453340d7844e4eb2038cb0d163101560be801300aa06cc038835f26ed01c63b780d700aa197413892b300e215641c340718e16291202ac0d7028e015400980d700e206cc0e1846502ea2a720e1c0550026035c3179913036a095c983876f0ba256f40388017001a09c40d998a903821e14aa582b483830d944a140558026035c3179913036a089c13881b330724ffc02a93770cba1e5439e862f04e2497c0cbc17112c1015606b862f0c7a035c9ff9839002618bcc8981b5044e09c40d986590d7e497c0cb805500a21e144b041978d7e18bc13886df1496228c3a0942080ab004c983876f01ae18bc2e89913036a089c0d993ff0d7e497c32186593072095c13898a900aa0704bec81971442214480e8b1f1a26137410441c180264c1c3b780d70c5e1744c8981b5044e06cc9ff86bf24be190cc1c825704e262a402a8943032f1e1427e899081af004c0d998a909e901560be801304be06d40c592a1036662a4c1c84f48027015400980d7032e1c745d096d3047a4c0cc878469083241e4bf140d780aa004c0cb87e50e3a035c3ab419780aa004cb3f817d934208f206bc73b1741015606b8055006e24dc1a640d78002035c0be893700a905f61a6805481af015400986630c9e1b1cb48967f0ede035c27a9303268e659c34f966681af18240cb817d0c6d))) (q (ReplayFast.packedGroup 6 0x1e2635f9704852b012c30a89d11ebe5ccc14a459f8b72004a272c59f143e2d9c0528aff0f1230d42729165143e2d9c4048c290e3a30dc1d08a108f13281c3c48c17143e5c9c5b34789945620246148a23143e2d9c0528aff0fb61e244cc80ed185a28bc61b8c2b101230a40f58a0c945f1584c3b8c3094572024614871d074230da404ca1f16ce2024b414173832605cc0fe48099856287c4048b66944f01d40d94a23943e2d9c03a81b30b3e287c0ba8b668b3f30bc5038a1f16ce029457f82530ace156c61b8c310e761cd40c792eb088a30b407887171872167cbb786b3302a30d250fc56d186e15a450f4a21873e105250fc71d185d284e0108fd0903b5f3444c881d119e591c08e44e589ca30aa508d727182d283638a8c38940f281c615480990120294506841b1871202661a87031011283e0108012941b2bfc2d08a0704a6008e3498ac90f4a008a503c4e109c630d401b8afe811f02940478020940b0294a1780210255280e0528021025d083e107846c83d307a42684a01a252404489543398802101449f42fb86720bea4ffc0391e5e51a2226c255089927f6521850493f710143768ef28f3f1eb43cf49f9814e505246fd27b0aaa237cae449f585960b3c1db49f1806257122e1c5f919624cfa278c5c309e101a6ae48069055d27be117893693db180479244ef9fe63e9c161903a84bb13bc12e49e9814a1b1a4b1c7d313d124064b189008d0b0bdc17986852c5927a63eb8d3493cf1a343db49e3814a00dc1d284e12cd1277e354867b0e01277605d94b2938b0f646d249b7814a00dc4a398110d8d01be037819a934b54ccb3749a1803e0d247b349939c02377c34a8dda932342fc686496389b6258c4c88c4b079a31524c8c3d307b236024bdccfd1a2125be310829692db29240d8496b8312652a4b3c4d51bc103061c480c1284102960529746886310c4141496594b60b6a2cfc59f0b3a30e2341c1850d05258e6858c2d079e34024b0c35912cd25463d894ba929f55548b643b5a6c20ed454c494b8d6a2b2a4a3d7a3070b13841c246878d0e375a48cc255123124e68c5833b21c924de11a814d03f9164e20e859292671e14a4a49099212460a2ebc01f09fe175a2d4d1a10b524632488c7e3122124c607382010ff524ae334846c92532d4c77b49278532536248fc44f09212466129896a80fb01f47e5432ba772269c19549158fbe1c3c374864f12dd2446bb286e89213149484d47f59f5a2f622cbc6110b2e1fd43824903a4fa37ba477ca331bdd221e443849891db468486f82c122c9237e3dd925e91b3025471d48d38ac22d1a465c2db05a6025c462c379055d23068b485c922c922ee9a98a9d06d122de16090d6914716842d18c26911f188c9dc488d89aa138c5a7488784ea2a522a4c1a30a9121f626e85611b7521e62718b0090ef114461948718a6a3892437c599039121a65fa8bff09be2bca3f0cde316b2137c6f946d78dae091a3bcc7e10ef11d0e4dd8c20838b26ec0e2465b8e86196a1f4c5b307d11f3e3e7982c90cb2b146664859845e2712193c681064d21561398946907f000401b8aa49073000401b8ac2906f000401b8a26906b000401b8a028ffb09bc44746658cca1ff2322c7bb0c8920be12c8886802b0054372477f8a321dfa13ac2751145165e4dd859687fb14941fe481f8c222ab21bdc34b06f520262b68b66900f5eac212c42508691f861d18d688f9323b46a2445388a618da3e0d6ab2c65147628e8a8313b915d611682350ae9078e0ef81e303c23faa197c32f129208bc99e47b7a1be09fc8c147959a822ecc6a941799eea139c10d416782f2059c01446258c4a253a0efd0a52372077c82144a1894247da3bdc67d2e2651423a0c17b12c51ce62a7823e8e6f3d7c073948d06a51cb63968cb48e1b367459e45ef961245d21dec24f07790bf638682fd0bdd0c9e19396c28e5b21dc2718b228a3b14744ee471f8532595a17ec30905fa408a386d001219e0c0c87a470582121bce522925e8db31bb42718f748dab042452543f987f245d2361c58f181d1abe04f86a7812a00a227ac7ab09e91a7612996c68d0f168c2c78c748d0725ec1e3467f8b163e2a338c3a107362cb232dc4550aa107260e480c68217133cb27810a8ca307f4326ca5310a1189631287e08c970074268464994460ca41178a108c8713842718b608c7b166c31bc1fd09a118ce841909710224262316c1d1098d17ce0fe8aa90999029e05380a500410d4651183510be5174631685d1177118b62b68d5c8c4b07840f18fec8beb21442cd45f382120ca22f5cced0b4a30922e8c5610ada2eda2ddd3b71cc2492a085c4cd0996042cbda459b92a221e22ccc22f044e08322c6c5152309162686f91a105863f4214ac10924bd080e90782030ada0a520fec10715b901a603484d083e3134408398d4835f06bc0fe81f1047d15d606386ae8a8f11dc9ab45458d6637922a1d27b1bdd14ce31f86d48a1706142fa83c1148a17aa27ec0cf023513d63d987bb0f7e17da278c6252b4913a634191f089b3039c0bb81f90ff5043e10081f5021d131e3b6858889730d9c0d944b7b26a330a250ca7d1a06314a0c1c2530305126e077948488ff11fc2dd40bf8aea08fc05f8028890b1f7c242449992b25032224c49908922db224cc3d91221123616c801281a7) (q (ReplayFast.packedGroup 6 0x14647d5803b0dae09dc27786608daf04dc42488270dad1b764a3803708311b5e0d18e228d3b1a7424a91a08d4f0afcac540b9ad0e154493d872f0aa6064c3d587b3017202ec11282af13951a769038495233119e610c87f88c8f1a9c9ca45d7849a288226cc15309b10b8600885d68037006c1704485843212122f9c1cf0c8d157eb0f815f806e057a156c4330d190a9e15685e704e2176c37982a689e30954bae80a50d39135614387fc877f17f41df4453808217ca05fc273017d0d3612c89f285c3003422942af93761c1214ac4490f1d09d612485a301aa4b2cc5242038dd2086437341e389c2259a0efc4e109aa31aa0afc0a70cfa5e7cb4b8e788167078c0ef904b03ba42a2042c799010a057c33482192f3e17c430496f91cf24ab4158863b0d1661341019261117609d41658295055e02ca13ad84d06d22f84250817702ca25242cd87b68407057c10c80850f221e5cc2686092df239e4718831b0c761a2c1ae835f06f6039c39b948d298a09d4059815f0cd208643cb86091cf25e7c95682af06ba13c4168846108be080c4cf42af8f2e0ac493088bb055e128452b83a4855f2f848b7917906ce149c84a40b39b36372468a8d49168a1e2412880b2810b057c30482191cf24ab41588111014e549c15782cb26a60b847e3911522c644c48af826900b6109c05a8033010a200c1b3835d0fd6424c09a915085c30b2c05286690dda595c2af42af814e057c16880a52a4e19a410c979f32c227ec2f8831b0c121b747189711296a04aca5c86d7055e029c5278747041d057e304815f2f3e0d34b7c86790fba262c30496f91cf20d341c38a23080208a4779899b02fa07b456889cd05c1288ebcf86790be21824b7c834d255a0c6c135873b0026117c0538ad10922166c4ce82e08117022c1bb4a1f86364ab45288866943b0ac401048b7a2ba22dc8bd4a0384ae2b9a4fac6131e6127c6a6c86392a35277e9578aa6937b0b143a781a9266d26c6025860f13ea03aa2cac1a9057e27c209ec6010da212bc09e8594935b186c76349a7808259d24a8c21908d90dee10a837a82df05bcc5946c38c4a13922f4d27d04ea595a2c6c235071a269a23dd37b07150ffe50383b687135724569432187fe2c9a0cac1950711044e25881128513176c14482aa824f049c23d42f98bae1ecc3dd868909e908ee19085a10d85080e290858c83b754d42f4820282a70d9c779823b02a60be41af81db0aab0d940b6802b080610142008eef1dee0db460c8c9c84773bcc17c81532b0e0ce20a9c153014e0be4009415385f210141af802b02a626b40be8ef31dde38541b681a916f9054e0a982f908be1f0c11d89cd09a2198c6238f0882a70be42aa845f1452054a2aac2f9080205f468b42f9937a19a41b289df137a155405282f88aab061411b87c30f6208c43df8def13621554516987b2afa5b6c40f895093bf0ac4289853b1df60cec74c49bdad7e00aa443d0e120720c348d4485b8baa173c1628ea68d4f040450146538366163c54d463d8a4a148484e41c784ae02940008211042a4c3405c81c700821a9a096c0a50002095c0d881b3013e287411686532caa4f64c59863d153663fcc2989850b3e166c096463d8c7a62cc32981b306c6095c9ec874b11da468486f909b007608ccaec911d0c3a4d2231ed8b30ca606cc052800104ae06c404f81892caa4f64136885b08ba18f242dc363130a4182329c257036206cc230865331664f64b3c865d013e0294548800101d604b422f81e90b35206602696748b1f029440c44198832138c26a8b2086e7163c1b9432789960c9c26643e18c060f8239cc73904d5215e03c8bf88dbf029401b8bf91b4a0e8ca7346dd806e277a1dac0a7065d0b8e33d82e2866b1acc26d833485f71c844ac42198cce057a087c247021e039a0f8c1f12639057e01b801300421c0c0af88f508be118417d86630c12086435683b50cf6367c34f96371089086601b8001143e08621dac6ad1d0219ec42b415f85f6193c01b8a1f0dbe1b743048001137a004c0108095013e1c0c443818d069e19f433c885b02be095ca9583b485f70bec447c46100250bee01b80130042117c7a598e70c9e198c50f86df0dba18240008765144619ec33e86a1331e223ca04885705f605d40968a2b84f20ad41d08b129447182401b800104321ab23b2c6790ec9287e3338a1f1452117c0094a1f8cc6199c0a9c401046e08a40098d1703623d2c4e68a6680ef001c03b815294231834c384997858265420abc2bf02ad0786161899703422842001c52303c2000a508d2950111283602d97ac940f3d2c37241b9834606e24e8c0a5141d246e0588f65123651a24d0d88d1bdd17a62c785e91bee575a4a4c1fd10a122e62eb8d749013460c34691a32136465401e928481b71e4c3c684c501b51e266c483cd1b35192616980208a170ac4010823c86f725f43f984e486a3010c0d8432f85b6004a10cc7df0431059e52481671bdd0a5630a82952e66252214ac615052a0114197835507d60edc45c8648865f0a54022861513760edc1ae850b2ad61c3c522832e852b18541a8867d052a1afc35442958c2a0d4433e93391476073c4d08f690d21069e30a89bb268e012c3c48295323219f405d876b07d60dec0d380e486f70a6c14e837b0bf11e2602586150f1257a4355803701c9) (ReplayFast.packedGroup 6 0x264118828901d60b2c2f98123045e57241b381570e2e2ad4c7f846682af03b41b38157020209bc0258099010208c41138417045217cc09180a5041a3f548a0909f22b606841d6976b17a508a6114916c846308bc45e834510b10206076810101fa08bc0ab83633286020464d4229860a44c2040c22701da012c1b1841704de02644a0990b05620404117815701fa650c1b381330246040c05280370222178410d822922fa445c7e480810d2e016c8b997570ee245ba114c22701da012c1b1841704de02644a08101045e055c07e994307820d9c09180a5041a3f548ad9123213e1ff48a04081884e445c7e49095226609a402d802f010202d43f7420d814a00dc10d86970dd905f60be847317860e5c10f417d890630020abc35d01db048c00982d101da040c091815702fa004c15880ff02222164106927d07ce08c47e891a304524632118c03702ae0404081812301fa083411782f311ca0294710885684531814bef420d8202055c07e820c81db0404081815701fa05f457182f305ba03fc11a8227045e03b405290df21ba08c41468859046e0eec1144237a1aa032447298b9071a49f41e587ab07ce0c4495d90db10ba12f4967831d0f2908c609182d1002508a6080822f02ae03f4ca1820d85e60d0c42c417d82ae161c2f2810115c603fc09180fd044e08a40be90df21ca437487186d1092a08c40918037107505f6106826701fa040409180ff02ae08a42c3866d15c60bcc16e8103006e05f47098fd51fa63f447e7830b0da2109c24a8fc9077608dc7e282d51f7e325c66886212c8651cc25f8907121621ac47f89170de21bbc34d87cd120908363028601235505f60ab85870bca048c113820d04fa05f402d8231224505f60be820c84fb048c088827d046e5c2c88e427d8062044436882bd01fa040407f822915c600dc11b82d50e0a446a11bc5870bca089c118c2db0c8d083607e8101024603fc0ab82290b0e1794179810323560c2c8bd83bb041a017402d91912242116493e885884530ac473193a4841b044494b417d82225d320abc1230026048cbc783b32422040c07e81111c4205f4628820d0d1a129c252848921ca427c3ac857f234a055c09c420d8562218c106908282fb08a490880fd1c42048cbc783b3020608d4052803708b619a40be87ab17f2155c0d18dfb2a6a1a5c84f422982460b6a106c2b10c0e597c0d4813882fb0ecc081822725761b7c09c415385621bf483040af8ef21fd45fd40398aba394a015c0a7025d002677980391e2a00240158403080a1004057820d139a054c2308e1502fa06a45be8b810e2e0db44c38eef06b23bda0a9c20d00723c54004802b051a054a106c0391e2a02bc004802b051a1014230835d0ede38540be8eef03520db42f08b7c815f00e478a80090056100c2028401015e11841ae8e1502fa3bbc0d4836d177a2eec1b191f9079a3bda0a9c46105a102be004802b051a1184168817d067100e6004802b051a08dc20182290462100431d82bb00723bbc1af835d06b20b4c77b98ff102a1c5c0d88338807318ecac3803900560ccc15d863b051a0d9c1698555067100e6015836d1cde18ec11b87b1045210143df875703621d3c0d28bc8801300ac2018229046210142008ef3007209f472280091dde054cacf836d1daa0d8c77b83ad1abe33cc5fb83d907b630fc6b28797042100e601c83671de600e41ae8eef015e3bec2ff8e6f035b04d41fe40399df600e406480af00563bcc15d8e9910ca3dbc42187f11e9102be24e8ef7015e00ac14684030f860834c988f150f3a09f40158237080608a42028ed51c8a3bbc0a983ad052639bc7a58ef3035a38541b681a1177508362018407041a0324aca827d17ee00ac20184051daa15dc777420d815e26e477d40af815e127477d802b080610142038ef71daa489478194512b3e0bd41798f191c8a17b400f83531dde08341b68ef2841b0c3c2018405080233cc67a83cf07a2246a057c49d096602bc1068f151dee39bc779823704523d2c70a81ad0342568420586ff173600ac18c8ef708060c0ca828bce8dff100c2038b93079a2eb2106c0af05ba12741148231052624a410640af85ba127477d840102a61bfc4e689291d32391449080af1092204ca3481d90fb91bfe24e835b02a600ac20184051dee391477783030aef0eb4779836d19e512ce25983670966054c4e68efb0aee3a62259c68b05ba1274114823109660a4c908820d8192083427287891cdd12ce24e8ef309660d7477744b39dee00ac2018405075a0db46b0449d893a1bfc259879d9df612a478446ff893a12cc0648e6f1df60d8c74c88650fd63ca2259c3630525127678a81531c8a251c78c821912923bec259849d1e223c0c3ce86fe9293054c77d83611d3227344329246928f3bec1b08e99139a054c2bbc5771c891ff60d0836d075a2eea004c00902a60a4a1b8c62f06e11fe60fe84cc8fd7149477d47dd8806128477b40ab814e02aa3dbc7e704051e3e10c815c8f13077477b472f8bfe6502247cd6f15c662042474479875a11e2382c49519911bce84a8305211d1b9eb2793ff08cd1b5e1af98b28d3b13bc25791a08a53014cc7844ef89de401c02998f120fe12ac83b44ef8d3a41dc255907f09de41ec287c50f0a524e640078011169113be45f8fef20ee12ac83f98f1008e))))) (q (q (q (ReplayFast.packedGroup 6 0x84134821f042600040ec827d06320a6c1598b9721ca3fcc301899d0b36117c12a8107015a133463689fe853709f4158802105620a6a18cd0c504fa084c158802122464034186911d0e5a0a6e3818785281a60546cf427d843e02e20dfc21f042609f414d8a1c817306fc15980b914010a6e1e689a70d1909f61588021056209f4ab282571b3e05b49ec427da7fa14dcbee89430b1e484212ac09f012a29243e84073a0b601cc4cd421f88c209a2109c2b113a107de006801711b1027612b80a52686025404f829304f9018612b80a5000208d4030810712d9024e0528001013a024c18c41eb8cc651320d5c18f04ae0c641a892c681e719a4009408d8c7609a202fc05f04260294079808d192a2e1c0d58cdd0e2e65720d5c0a5170e093401b8cd907b61f3c34a8899066a23e46678c0d043d0236052821301e607ac053808d07b206ac0fb821f176a15b4b888d5925d626d210fc0a5301a0dda0fbc21303d6023407983d90356029410f8255113223e40fb94571b9907de1ec81ab006e5ee2046c21f042603cc0f581f705360c8c046429b9ab635441ed8695066907de10f81eb014e03cc109810303ee588461e41f7811a603427081f684ab1f642eb8413180507de0528376811b0a6c0528255011a60340fb83db27b616841bb408d811a0f6c2a28338811b4f6c19a808d1b710a6e01b829a867300dc05283db18060e7c14d97cc864700dc27097b8843f1c5c052821300be03cc0f5840906464e7419c9745043e138401b8d49301a5ee210fc8971246087c2994339814a4e7444b89231b96138434b9763126a1ac46f799111bc50ca6040812e85371a5cb3741eb806e084c0528bff073e0a6cb3481eb0e2e37d20f5c03703d6372214dc037014a301c01b8d57301a078c6e440f38426017c01b8d270fb202945cf8c870bae226447c824d01e634ac6068d1481e71c5c052969080bf084c07a805f01e5087e34b83a480bf029c02f8101056204447e3829b0652087c88a815f26a6016c8b683e122bd0a6e053805f05320a6c1d6840f067204acad488c0867343541588338875b3f1c158811105b645ac1b3935322be2654454880d00f2022202fc0a7025612a420480a502fa1c2c38d871700be0eb219cc33b22bd087e080992506720ca2079ccef01e6087c6a440f384260f6c0798d5a843f00dc6ab84e10d2e084c0528bb5049a29b4be78d510ac61ac4c888d5481e71c5c05280f2842703d425984a52a92350c0528213301a096c6d180371b561acc6d780a5043e093c5648d9a896702942b6821e8953040414c969b038a64941948743014e183c51f44a59b5a4bfc6ac449d86f223142fc8a450d11121e14e84028907393c01885a688ef067cac4901c817302e425484b5225902e680a84a72025002600480b8828700240a1447380121ce2087c009021d036e00480da886f00242e141af801206ba218c00912c910a60048930884f00242a34417801221b205fc009017d0c06004830080c70024031425b8012096a1a6c00906991036004848680f7002403d440b801217da203c0090ae5101600484f8873300242624375801226ca17bc00924a109ce004847684d7002421b423f80124c7a0e7c00904d5072e004823e830353bc27d97ea822f002401b800108520e6202fc05f022e0b6a09dc1cb0301045e1ae80bb06c6222c342962312bd017e004801304e6017c1ba8655022d017ec3d860b0bb2004c02f82f7001202ec99f96f32cc2088c11781cf02764d645358a732e610bde00480130cce61ec37a86f70bb202ec1b1933f05ee28fc1f187e904d50c9600483250ab1017e05d80a501ce095c13980e50082017a201d83d0e8510063f986cb09c90f9e997967726ee0d149fe840107ce18bc20e8009014a000438d8117013e0dd415743e787ce1cf408a818d26ee0dac0ce874b32c60d741af8825078245748bd9095116e435c1d3803b08610f0655a83c08803004c36b937687cf0d649bb43d18c2a0b6a1e7c2510d6603c440e8974879b05b454d43c189ca243c4bd43bb8e3a17021d6ca4527c50e2628586af04790ce60538a3e864f1afc3db431d8e1e1c842fc43198012095c3fb43118e06283a17ac21925250bce2d2840c85ab4d044f88ae2857b12c479442038d7a080a134c26920c10aee372859a84d30ac42dc8268852700243fd4289950e63fa13ec25713b509a613497e3058a0ae489042699f7e3f4c15d97e284cf08641524237ab9249ec9bd423192c20fda107d51b15c60c9a09ec13d28da3afa082c2cb26bd03f60048363044e09bc0258099041a08d44f0822f31fe03fc091810301fa141c10740fd80120d8c113826f00960264106823513c26604295822f0202052c07e99433216041430c80ff0246040c96c8509321e0e2416c8645145a19a42fc87270ece028c288420d84de012c04c81652e6d03b60f197b8810303b41b1808082af468430f918c810303b4040822904de012c04c80ff0246040c08080fd022208c40ab917d22ea3f24899921d041a57248b884670ebe1dc48b9422985964b72106d17b243a4574162804b04de0a241a2847524fa0a443a284590ee245c4475916e82af03b4040810104de012c04c823101fe048c08180fd046a0a2407582cb02ae0a84b678a3509aa11643b8846682af0204076804b020203fc113841704de) (ReplayFast.packedGroup 6 0x18da027c04f0197097c0f69896809f319c12f80a9183e02945828095013e01d400082530e06319456d897118ba113cbb980cb1886496c61d810d2496013c17b81d11cc107d663387d5014a2c1412884151132233c47c8445089e31740e484c30bf601d42b3846f0b16317c0ba930d0e46160c06c41df98ca061e0c780a5160a1cd4222818725d631720c3c4e704a21f6407886b329820aa491895d311a218ec44d98010efa061c63441c984a203c426e899925c625a43d1881718ce2324a4587348387462c5b89180835f088c54b419b9e96004a0bcc8710f2e3a1a0afc9830ace156c6e9414b82be4f8a0a1c0a504d905061538268824b18f42919096821f069409341018e463a1a07fc1a511c503e6c9489f681eb077c56f40e5a562219a06dd21f039208540c2880e816b00dc0008a38812363bc0088e0a80f70c5c07a8a4480575354c224027804e00ac507402da106427c1859094805701ec38783f5005a00ac12b816d06d2024406d80b50ca61cda06dc16d04ae0fd4a43999910e603e49a784050286010423a8065071d02461fa816d04ae01ec015879733324d3c020829280f70fd41e68027141d00b62cf802780564bf401687970f161e6403d8367042a012c0d380e50e2e1c8c09d835d2cea4fec4d087970f3252e4a878141004e05f48b498eb22c6111c8b3407b81b601ec38b863080f700b43cc879700f608544be835f005a18443cc878b0f2200ac00096ed0ef602440e7870f1489024633e86110f761bd4243885480f700b430887990056000404880db01fe0124b3a8101048e3d7c26c8235033601ec2a787bb09ea134c350810e820303fc016802b01220124b3a86110f32000426c810100f71e2c3c8807b14e2073a080c23500021eec4ac86a10201043e2cd85ee81ff024401686110f321e5c015887301fe5be424f81018bea17ba07fc02d0f2200ac000821914e21ba206dc02d0f321e5c52b4091805a18443c8802b0002543cc8c867d2dda1bec42a8437053a0b4a016c723005901be09285630ada36c2016c06f01fe00b44f283f5090900b604887172d22040406d806f07ea521c38b809125fa043c03783f5290e1c5c07f809100564bf4016835d2422335c0bc94c72e865652016c06f290e03fc048802b25fa5bb40168179298e0e34aca81c33331043e8ba949f06ce0d74ccc97fd22ca0e340be410181b61c8490b40db80de0fd4a4387210e2e024497e88c3042a48a44a1835f02ee0e34bd593990e2e0cc4b33406f812216dc3cd806f0e2e036c4a1969081b702442db879b00de1c5c9a99691074a11dc365406f80561e6c3c6820103ea024407f85b50f263d7c06d806f02021c8438b8247039e16dc00097bb009629ac14996750872153c148892e8203587c4af8041020101be0fa8201021a16ec493841708e601ba080d5952e0610c206dc72100563d7c12395a901fe1e4c3c681cf073216d4048800125b2036c080948d05221a2424e84f50806043a080c98f2c3d036e39095a90f1a0ac400080db0d12257c333859b13cd03fe048802b000203fc305862907ea1c3c38b872314e204042fc86810b3644ec8ba91a3060a5a4207fc02b0002040407f41419ebe653a080c70f0e42294a07fc7ad0f7600ac000877701fe04041b1861925721c3c391835d242e103452296fd057646848d1913b232a1a348ba9157157611e2080c0ff020256a40a0410185a603fc3d687bb00561ddc1fa88b50f3e4ae4b128207081a484408040ff82960b6c0a0897f01fd052e39188c326a603fe01582bb0b6a1eec3d6840d0f361ddc0ec80fe82830fd43cf413382662acc86c4133807e00ec84b409187ea024452b40e586c6295a049d8ef004d02460b680e50f36095c0488599012503960158b5101ca04cc7a581b2826700ac5a88257016a1e4c3c680e504e6182c0fa8f5f00020a2c37d873706a617e4b0f82ed008210c2072c0e50082550a072c02b16a2095c05a82470f1a1e4c000961f01ca02f4b6486190e1e1274bc041238246460c25591868247129c5bb41018b36202207fd01d232a45d48c191a3206a0c3c48d4093812606ba07ec6d100660efa05ad277031a010421440998cd20cba015ca05016a0404015812301fe08bc06f803706460cd419c809901ba63c445f861731de14bc41787150af61e6404082f913d102d6080948d005608bc06f803706460cd419c809901ba460c0a080b5232a12242748e750b6a0fa404091a32ffa467c2588d14816b0c8c06e83350056037c01b8339013208bc080948d028244ec8c18133046a076433a80b5040a052c8ab820b21be0d8c07e879705d1082e84d918303b2181c2d5888522ea082cbfe4205a13604cc8ce814d0a3e0d7486f860711090506102835f040e05041b383f90af621142f78cfe820300ac08080df006e0c8c19a8339013256541a496ec8057096401543398be2178c1378185137647c4354820b27f627f45128a15240a286219ac25913f10c8e12c89f904b2281406f80a70dba04bc04083f5030a02643cb998086330ad413c83a32efa2bc2159c2c921bd0a6e10c8800821f066c087427d8b1a497c1b84255adb60294c2c421f81a21392109c5ff087507ce1bb89d9074906fe1348f4b0562008412b8269042600040df821f03e6117c1358255133a007c229859b0e06198c515421f8562)) (q (ReplayFast.packedGroup 6 0x426c86f91831dae46820dad157026a053c1588fd1034206d486f829f2306181c484958a853f06d486f8fd1005e0ac4150829f2c150a860da82db029e199c86f860523464d74355429f9092202c70c8297aa2646320dacfd103420a5c88e9157026a0ac416591a1036a1d3c1d3887b10fe04c4486885b067d06d614b911d059606d48d08fd1034200bc8ab813506d64d4c2898159104620142e3918d2b920a5c88e802f22ae04d40d0851302b2208c40285c7231a23843f8882102621d3c42d856f068214fc1d5996c836b46848ab8135036a460a14bd157026a0ac41b682971fa200bc0d0805b03d638da14bd157051a0ac414f82d321be11841b68135029e460c51b8841109221340988827067e175414b8909034a2b3a14fc2cf234218ec14682d305b2455c1b682b1053e06943a783a710f622044268827159e25ba14fc2c9223a45948ab82cf23420ac41b6814f121206943a7845d074e463450d887a827b1e2c09e429d9efe4ec469e4291b21a52f4109421f814a000400e986c819f033c10f4115814a00dc08a86ec85131064217872c850f02bc9ff41fb859a00820f7c07b24bd072e0f781fb039509ce2718dc8844b063ca304087807638a40434221895e13ba10dc82b0659084610a80d90a39082e17197c10995030e37289c90b021614117930f018505fe0bf91a6840f12ac249919a83ff0ad40ff8418840b52d412c8363042108061b98cc70b42339a0ffc31507b60fb4271832083eb139c6ee41edb24212da0e2c1ff0525045608a97ab086a252c10d40938822024a038c0710ce207120f5c84d026213b4a7640af8cce004c17a87ab030e2e5447a862f0d7e220c01b80010cb2027c05741bb8376088444483b883bf4cbc01041d387ba26220e2cb19167e0e4c59841b58bfe0ff20cad58b1092001c17241818f2e1d543a98300827b1e440e7410f858604f2059c72313e902beb3b862308ea17e417793b8812702cc027406b8782074cb7985f905e25192034d657054217a200ad27d08b218d423d4009830e1b94b57801500125eac01b8f750126283c0c38001004e18444238e870d5a1bb4c31885501a202bc9db86d9006e000424890350e7e61b4034806b1ebe29ac16940af804e211c01b80010c221d94743801514c605ecb5780091eea5eac5078187015e246401384dd213606041b1813b021e45d20c0c4dd23420ac416d90df00ea180401d92e310361d3c0d28897036a104c60a417d89ba02ba004c00902f60d7c00a927d0d9e150a004c18702fa283c16d800906b2626c1698015004e076437280370c223a1c393851307620ac48ab82b3213627b48d04009941e061c0be82d3053e0b6c0e28015006e00040138369068e0e0c1a28343070206040208aa92b2a297421486e514c61844356873f00125d2c2f7874f04f1002628981950a5e544c00080090d8d065620c87ae830305f40c38a0f05a60d1c150803700020604c3186e48303061c507817d06d20d0c0e2818128a21b920c0c17d06d20d140c38a0f05b621bc4b9417d830e64cc01b8001141e0d740c0828706c6061c1c6838b044a0a2444e4093812600dc00087110e4a28e2049c6b90d7e283c00a87b50f5a061c01381eb0126065453186e48127077c35f8a0f002a1ed43d696af030e009c465817d0c320a1cad5809283d70d9c1af89031195077e35c8187109e1b920cac5df0e2223ba00ac0370002065400a85ed0cf100560c38037000200520e8ca7b1495065657081878cce283a0c0c29f032904563e48bab1a7503c6bb995dc81df2e6c34a804f17ae0f7c2d28a0b28b9013e0278c610ac203c2027c0f1009e03bc638404f822a2dbc02792c8822b15b4078410d8bb6177438440f1822a314c0868b6f01e231940c38c43072a0df444c88f9049e1f5c63389d30ac615a46308c5f0e761c6438a81810b9603d452f98188303162c06c818109f6196c3b6411598ce552458284e518ce1f940868b6f2576271c11182250796074462f87150229074663389c7079603c463284e529be074208ac0f118ca31a49d585630b16045406c41c994624c520c3c10d16de093c0788c6518ce158c2b48c6118be538493d94c32ee61c5422284eb18c6317407a8c6901b21d6c35995592ede646c478410d98ce03c463281c918a6061c0868c6083934cbc63340f198ce03c40e48c5d0d7a07aa0e8d6d918d107260788037160a319c26e81d100ea077c60f87172c0e199c0e482d9044e23c414692cf276a30ec32093b907a23a020efc037160a01fc3818b6e83a300dc58284dd04a64b8c40d88f7039303c401b8b0504a6319c38b87032c0e31a45b78223044a1f342b495590b96317c63185630b160456a308c6081e303c462e8c670d7a1e3c13d40f198ce1f8c0788667324e31842b1855b16de5c9c62f40f1806e2c1407884dd18a61f6c60f833716de03bc6308c67021b156c38e8c5e81df314c0528b0501de01d4054810d183e310ca7087472ee6111422f8c5d039227041d08c651ea2319a077cc5301de319c39d981503bd03be62980a5160a063c0e883a1072e307c62196570e8e58d4bb98115051a30ec62e84a101de1ada0e8c74b03ea1f540528b0504a2105444a892d292a61840c9c7290ea104360528b050002063c03a809f0152307c1c981c918ba4baca64844f18ce1eec2b38c5f0326) (q (ReplayFast.packedGroup 6 0x4d4c35582a51cf21e641bd41598e2a1aaa0abc45d0025042e4698b4a811f0854047405780ae184c3558e79004e03dc58f80e702164d4c3cc897c8217015c07b86ab0c261aa42f882e32df20c6c001859b123e082c428845d0e2a035ca9a40f78c261aac053812b0e46485a02bc0370d9a20fc309805701ee2d2c2b38b452e4e2caa02bc03702ae2d3430989f50d5a3a1c42386770cfa08643668057006e2c4441f8003326609a40ae944d051a042c5a582b51686104c44892cf0ace4ed45a2821b08820cac9dc82af044e0b840b493d92a69055e01b8b110fbe08644e48269163a0de4b27940908d5052601380090d5504fe2ff82908263185c37d80b4816319ecc49408f8c4a013a044c2691625021e4468a88802f005c00688fb011e59241354059804e013a02bcd1b006e2c7a01fc76d2b8d00c6ac0871d2b0214ec22e909500b2118401f80a700ae0aec018405780b211840438005014e166c2308056810f42544d680a700b2118401f80a90dca5fdc6088b5f034a46da02cc03f2b020614230845d010e02a437297f70a76425402c80b122ba01440d28c1080b356042978059045e56040c280470a760d7449b4087830a011cac0845d087e029c043822f044e00742034087830a1c44619405988ba546c053846100b2425404380a901124c3c26897ed00624f1c1364089830a560400e8087808e0614ac0846108ba021c05881fd007e09ec02c843f00ee029cbfb80891ebe1662058c4cd0d8a1342044c0e712862eba043c461007e1b940c280472b02117421f8077014e06640014077b0de297c27f863680b314ecac04057807e1b92028d15d0e9e45ea01fd5810a5e25fc0c2804708ba00fc01c84613266030c2a8931d000645cc8b89179029245da01cc6bd007100fe053845d0416166c0014039a95e663c31b89f50cf607c44d1850313d500c600291e721ea4774018803b2d2900c68f390f5058246da00ec01d152100168db874f23cd000e028859f007200fc8d080030062426c86f8601000a144c297919d026e23b4ac5403980a200c484d819d0346284a002c003000a11748c680312136437c01d803f23424594476874f2d29001601f91a11fa200c484d81a30b12001486f86010006185c1ac921722ea1ef481a808728b6077403b4005a1be014401f91a10006185c018909b1e0e455c09a8039223a09c409f81571fa2162405881a31c9e270c28c8483108221248ce918d24ae04c440592170df218e4b2790791582022481a85f9062e0dac002805900ae091406681dd0cda0b9c19e833f0ec206ea0abd157027e5604001413f8062426c86f813500a2000c289852f233a02c422e8021231a06747bf8f1d1c4502c686f803f234200c484d8fd10b121e0a01cd1570062426c01f91a100760adc1418849101600e42a48fd0807300c484d803f234208cc01d82b7050621043f6805100061174010918d033a00e494d4051807e014416980b126a6000a028c031213604fc164805122c904fe86f813f0062426c01d82b1007e4684001845d02ae45943a795d8827f00fc16d40b1816200fc018909b22ca014416d40b18062426c001852f233a04dc28982b1007e468422e80b10566180405691648163000c297919d231a1504018909b026e144c01f91a1223a0ebc45887ed11b6241c27b85cf321a4592056c1a52b1500fe001803f08c23f4201fc03f056200c484d9165034a000c30b8075036606d405690df01624674297850d06b245d409f95ab004e5b6422d90fb231a538402e843507b2021a09fc669007d02c601f80ad22ca00c486f909b005e06940018519026e1a9c2e7877f052d02b6018909b007e459403a805186ba06d201fc88f000700c484d8003034a4592001c0ad21be014401f80312136460c01e890922ca02c493a81591d8a04d48ce915706b245d4001919f0a56143422f94e1067623d44ce40b1914a34f2056c0511e9600fa028c0312136460c01e89092342084c454882900a245940d282a080a300c414f403f807e01441ae915680a34594199803f0062426c0da859e807f00c47e889092306437c532916480630d9c45f803f2306437c01888ed067500fe86f80512306148428b919f233a02b402891830a2e467436786f90a42467c86f803f0062144c8d086110f2e0d7c71283650e961cec0c297b311da16a488e854d0b5e18e40e896a680a3144c02898ee806300c48ce80b10a2e145409f91828163437c8b28031233a0d7c8ab80b123060a748c68a6508be3f42058c0b1233e14e4305916521be56d490b845b08c2468c282918d1fa2181412a413fab72467a058d0df117e460c8b280b114ca3f42058c0a7008622fc8c190df1ef202c4282949f07663dcc8ba40b184324ab430588bf2306162c018919d21be4654422851b04ca455c158899d027e1bec31786d50b2500c686f91650302468c30280b1233e0a9c290918308b611848c68fd1041200c470e42a7a1be45940c091a30c0a02c48cf836522ea527c15e918308b611848c68fd104ab01742ca4181830214c45084181843202c48cf90df230614840c0833b05620824010898507ce4be20c0d0df133a0cea058d0df016222fc056918281631be42968e2504320602056d8fb232a468c33782ad2afa15c4b00889f115611f405680b104aa40d2150c35d02b204d48ab429f91da) (ReplayFast.packedGroup 6 0x8042d08a09172215b409080e109f6571c32d810d0ed9071e45185a311ae071c38a9944838f168c0528afd09c6000a0a0c2b10281051e49281dc825b05b412b997881a7179406940c995ae004a038c1c7036602a403a80a5000207e412b81f7140603241e58a87135e65fc9ec989d0312163c554812d00e2230208dc5c9000501c615180711b3e069c27193a10b42046c654881b112e541c5bd412d825a605438d829b028d07e604f81b283ef029400081f683e3073411241eb8d7e174a0dac13506da07aa0d3c7db16d5026e01b80e713621b940d3950f268e18544e4816f0136012c13b95210dd21f7c3e380370dca59d4345944d019200047af8e870ca2000c0ff9597123105be04d89b1006e032413b93030dca51344e486e90d1606d441e80e7297254843e387df30a605bc48c81ff0005026e35c89b10136009c48986e483cf11c40de81e70e6615f43d188e7119a13020f3c7a10f4a5b94c8f417d82fa2b5a086c5e30219018603080d683bb05b409641d186120a120e7c4d7079d04762ed811c812314bc04841058c1e04120ddc7d90bad009601282e08037006400d41b5809a157a0c9c7110b2d063646f85528307138c43e418184ce26fa0bed3970cc905e60c282fa81830634060411d8bce21da07dc17d1ee903be0678b2501aa2c1a070cc8f01c203ec2f58ced184a04746748037163203bc0aec18328ae08741fd88f2823b03ec67680e1184a323c1ef92c5199503ee64780e1184a03ec2d18cca81f703ec67480e1184a09240ae8b1907ae033497a8ad911e623dc65e882d1036106c08e8b8f043a079c3918cda82bb057407d8ce901c23094052817911fa311426d96a9007e334a0bcc89b27d62f4465e415d995e03ec67480e1184a323c13a8cca81f700dc58c80e1184a323c66584e30b462b6465e841b171e1c8c2b48cda81c3057465e8c8f01c22c640138ced07b603ea070c15d197a323c070802719da0f6ca4b93da82bb4cb46658c8f07960f941f98caf19da1d743e686990b4255b449d88f902ba2c6405280e1171e093c039415d84a6138ca0140fb823e332a077c0e11632138c66540e1806e33a42708cca80e71f34bc1403f8206029c22793ef0db61194afe963c806b00d45f7803f17e60604077803f17e600d45f7815d03022f5c01f8bf300e600d407d80e115e200fc5f9818117ae2fbc3e595073006224c3d2891d0f0103ee12c817903022f5c01f8bf301f6541c449891d089a00d45f787cb30465f3a0c0cb9b007e2fcc01a8bef03262bc49ef8180832700fc5f9803517de2e6c13081790f4e0606aa8804e82f300d44fc8bf882bb1a545cd415b814e045e194812a81f700fc5f9807387b62e6a01fc7170e460e9201ac03f062200d201fc0350fce00dc578866712a65b64b578b9b179e2fcc02783bd2a5e03343e6893d29ee1a2c97b8be6806b2f5c3ed803503e601cc38e8bf10dda54d43a680f129865acc38f965717ce2fb45e78bb1051a1d8c07d403597ae4e7444c88f90fb6045c01b8af104a2056ca9a83a502ba00fc2e584230d4a113c01a8462807f26a411d84fb0cb61c9401f415d82b60e944d48239022e056ca9a87df13521b8c3ef86a30d421e2c205415b97ae4e7444c88f902b60ddc38a89a917ae4e7444c88f902b60ddc35d8bf302ba162ca97823b0a0207344d486bb0fc6045c3718847103d05763f18893123a2f5c08b86e10d162e6c1ed878682b72f5c3ed803715e209444d4815d02b6172c26e8be70d7a60620aec73b0fc62a1438387131472073a0adc9a917e608ec2ce8be90e3213ec32d803e822f198c5eb87db0cce2e0c01b8af113522fc482d98e1112a24b4327865902b62f9c26e920f2a6a0e9408b803f847600fca9741178c9e18ec0c9811682b72fc43338b830c762f5ca9a80f1301a2efc9598bb1076e01d40ad40c5818a223c03240c58cce0192044c0c530d9019601a80030dca0574032859b117e2a440d998b308ba09b4a8d84d12fda09a2032c08900ca186c9a9815d08ba011c00080350dca000c0ac859b00ef01dc0cc406582ba022422e80350dca19240bc80650002000c2cd817f9ebe114a0bcc15d011211740238001006a1b94001859b0c2e22fcc7898ef0a5e1c44619816906b227ba044c0890006057401a86e506ce01e4070415d806a1b9400180a5014e04aca5a808904de4d4c30d846b02ba22fcad4836300f20814028988b17f22fbc027888b094211444ef817f26620dba0aec0a702560224235861b26a609bca5a80a5006a1b9400181591bb62fc403c939f041a004c0bf812f05b2255c0fc863913be1a1a044c8bf03660b6c11e808882b30564334888e82b3000c38e80352caa1c6cc3f88bf30ba485c22e81b3025659542cd981906ed02de59784e71ae5022603c8b82806b02240ac88bf02f202dc01a86aa816f009c3cc80578fe6013a01ac057022205740ac8179043222fc04480010006184c4fa8e871472298ca26852f006a28acc5983188113056402b81110006184c11580e7009a485c41e855f048e009c05b86ab108e61b49dc8219011205bc0bc8009118105a63f98215009d0226155808882bb015c088821902b2000430986bd0dd21f7cc0b86ad13ea1cfccc7986d08ba089c0af95350882087c71d415980ae0444000861302b21f8c10c87fe82b322fc3098159242e)))) (q (q (ReplayFast.packedGroup 6 0x420a08ac3b103b501ce3c2827c80bf18bc3339913030d00fe08e8df50e2e01cc637803f16ae032c02f8114823b01cc63780cb007e2d5c02fc05f02b904566f9807318de00fc5ab80cb1bea59cc20d8dab07b21f54c00889911f2045401f8b5700e631bc122805f0b9504562d1807e80e7045408e803f16ae094c20487771b5601fc02f8df500e623f434780ca823b55446d5405f807e09cc5ab403f9a4e00fc12c806902b500fe03480a517fe00fc065805f1b5625741cf83a3021a37cc334898d07760e444d291a880bf032c637806900fe017ca938df5134a16b41ef811d1b2a0f8c2e091ea807f00fc6d580a52a9259a201fc0a5180e00fc0528bff1072096c2b68df2807f31bc03f8df505e600fc0f1411d87aa0b7ca2a8861028904560138df48227184c74093b681db19f457196c330d9022e2cd844f0415021e10a86c280ff022c0018c5b0116000c04386bd00fe199c08e972b0dca1f7c046ce8714c5022e04580371b92000c046812101466444076408d811600dc6e48d15011a013c03f800300d2281404095031b364fac44b892300be1ad405386d30c7611ac22780ec8117029404598cc811b01a40538d1504b2045a045c07f014e0564495407f822a00d4010807f1986022c6cd839f1f8d022e089954903e6050a03fc1131986045401a807f168a022caa48d9a8117044c6618115006a01fc5a280371b92017c03a81bb112e248c045808d084203b4b8892eb06ed022e6618115006a01fc5a2805f062e044c03a964f2e22022a08ac113265e366c0928dcd02be1f8c08a415f814a2d146e4984903ba013a0a1cc5b0005049638b8112822b0474001411380060454089811d806e080c04341158006278c62d41138006044c3d68dcb18b603b4052986b006a113c3394113874a00dc00180870f5653240af40f3a27a40e4181917881e318f40929186817318140d181950cc102de089837e80c3000c053859b08be02e403080b708c22d5205cc001022a5e7a030c061014e166c22f80010042025c0bf4061814e025422f859b0002018407980a7015209b405b846101e202e408e94fb074225ac12f870c823b029c2cd845f016e0004230865d16aa045435440b9814e118405b80f100c202a41368095013e166c22f951b083a00040fe86370ff200a408e86c1090202e40db85bd07dd02e6bea93570171018605380a904da025404f859b08be546c20e80b7000211840b687d103ba018400f82431866114c30481bf01e103ce7aa845281e35ffc15284a2816f029c00180f1015209b407980b702860e6c1c994fb03be1c320a1c003014e03c4054826d01e602dc2cd845f2a36050c147800100ea18ec163885310ea55340a79993031e1da436d414f9ba2139c5a341439a9a139c59440f38006029c07880a90b36117ca8d841d27fa632ca8d841d014e0004305849881e3029c001859b08be546c20e84bb08c200d40108669059e53ec079839d01e202da079d0d501e6445208fc22f044e2a4420341138226070a086c11f021a440208fc11f1846095c0b6810d19b2156ccbc8cde823f047c66f810d0ab6336208fc11f19d6043466c85670e2e038208fc10d19b2063c4e88b170ace03849758c4702ba3232086c10d01c2047c2b68561171a07dc66f411f821a0384b50811f028633ac65d83dd0b4a043407089d1106a158466f818f27b605cc623411f828633ac4e88b170196053c65d9613023d053eaa88c22823f047c664410d828633ac3e689d1162e094c0658cc904da097408680d100e6057447988fd1846217c48e889b029e0c4ca7489ab2ada0b746728cbb12b632b20aec5a502b9053ec10961282871c54ca48b8d0286000a0a5c14b0d9a21a426f87e10746368a0a5cb5915e60e8c59d412d89ce1f6412880cd27d60f649858a9f113201d410e88312796079208ac5dd0bda19ec24840f78dba000a079d16112aa457a060c0c12aed039645788ac81270854049406980d2029c01b80f708d901b636e89c501e901a605380f30aca1e5ca9380a3014e01a4072862b02961c8c3cc80270e1e0614c318115010a01b4a5c884480db618c094806d103e0c7a072c565014604f2034c5650146182405280370f221c8c3c5842700d237ba067c0e50255032e0658d2d019e156c69340cf8e3a34d4b7a80cb8196033c69387172d01033e065802703da2e9406580a5164613940e685b11a62346c39680cf037a04b439d89632e5e647c0a788f71036289c27e412d89ca07b45d280a51646032c0e6872d1a3616c4698812d04a6063c2ab844503ce532469041cd89ca04b40f68ba5014a2c8c07380cf207104b60658027039d032e0f68ba51a6e032c2c585a50b3a16442728d2703e234c2065c1ed174a063c0528837025a032c69381ff1a1a26440e693da81975a0409681ed174a063c05280cb25d634344c887c127b507fe0f68ba503ef097c82f412d83da04b45d241ed833a15a4693871d2c4d073eb8684e4839b1f040b9c44f02e61b6a067c0cf019a346a0e3c0e71f15065e60885c5174d04864d28d2b0d263452086c1c7004e64842d0810d038e162c10081cd049604846758197172215b438e80e0832f07c46718561124a0382090c6cd02422e440f88ce30ac207740704121963606744c0819d197e048427d94c30e76065cb8381cf19a904360e380a503da) (q (ReplayFast.packedGroup 6 0x2744c4580030562029c043811722ba0f7c1ed825918ad026e00180a70a7656a484981a301fe12ac7ed40978d2e01fa04ac0c500c20192049c601058202b2047c0e500690236022810c80af01a402b405982a20162045c003014e26da043d15f22d645b47e38a4101f901ce0018111141901c636f800280df0554450406b87b2035418a406786ce0cba031c0a5318200dc06584e10005017e40788332e79015e002808a8017181c0dc400980ae027c12b8003001200dc00086dd0d7a011422f896b0c6d002600480370002002c02bc0570089002e0b68095001500260228009015205b449296af006e118422f8a9100064c3c13c8a2b00c6060c08540578cce0082004c057124a017cb57806f00ce00dc279953501a200248164067806e13cc02095352c3e3d7c0f587230ba205bc1d8849a80c7001401b81252c325ffa02fc9251bdd015e02b81fb0089015e12b816d0362017c022405586ca2ff2029c3cb07820a54ba084251c21011e1aa8072808b00143724039800a0ffa012c0052a0100763558005803a000c00280370432118c23599331002184cc3f8047030214ec29780710aa20ec200ec01d0006001401b80e70432118c23599330c2661fc02386dd0062060429d852f0072030c0988359027a3a04108401d800a1af4cc782190dd21f7c4fa8462800b01540138055008a001400e8219006e0094a57805308ba015c1e689110292229ca9a4057b0a65862029c053004b211c002821900490156002821900aa211c02b8025a6f6009422c40578c22001402a805308ba0864c9994af12220074c738847006e039c74086ad0cf6034cc36822f0d060f0402b8ad10d3e22dc5f0405780ea02a405084750191014e10c9933000a00dc00080132d320b6c23682d90d5a014c08995c901a6297202ac915008b001410c86bd2eca4dec012c0670919001601b800108aa0014350831c800b0014743821913aa298a005ca9103550016005817b0c22113c005801d08aa05d401b80e708ae08644ea8e8106ce00dc000883331ce000403580050dba29641af8096800b415417e800501de599a005c44f0432275400e803700164c74012816b0366063cc59845d013a039c2df81c7012628ac0474025889e002c98e801d006e009422e804501ce16fc0e38056808b18440128021006e3a04012801d0142011404d9619029201541449164808b00dc000801d089e002c98e821910de64cc45c402580163a1c10c969902b601144a88063004a11041574063803a113c00996991d0e254498e845704322754c4c887101b608dc04d82d6808b0074b4c815b089e002c2df80d9006e039c07980868017115c22a801d006e0004a6184fb00165a640ad86ad0cf6131c116822f031a0eda005ce870002117429e861130c616cc74087652a3a18b4005804506d100760318799043200dc00099330006283c7a88703011a09a4308803700023ce47438b130e4e0074c36408d8026019c31c964f17be4d22031c7990162028401b80011e72023406b8063016657cc2ba40b38432026c16940638162028401b8063038a039a031c2191d0e023405980d72cae275479c80b10152117403a8037016a018a059c03700021f9c549861505a5018e10c80d713aa3ce405880a10152117401b800120920e940598223044e57cc06388b90f76152c3db82630396018c29e40b3816202a410c80d713aa3ce422e9049074a02340508067006e0004b03834f004a02fc0594025b266009206bc08d108e3ce405880a101521174033803708b25d94267986d0f6e03b41138235052602ca064cbdb016b1bb433f80b481670ac410c86cd13920b4c1b0841f0d3e0524059408d908e3ce405880a108ba019c10c9933011a1164267986d13ae041c23a408d81620864c9988471d0e028404680250192042451e40c9889e211c22e806713ae0d6400a408d81620b240be808c816b3dd437697ab034e4e82058c219006e00042369699016202d422a8457019264cc16d809b26a6014c080815b004a0d542ba82af047d032610c848c816b5a6410c848d01624decc3684cf046a5724c998c7705b502ce4e7911522d61cbc8af408b8d56184c17180b30116166cb7c820b10a2117406b8715033102ce309859b27324d4c105804708b60b6c0ab409781f649f41d84039843201a400086130192011c22e89c932662374c0a811f3166025cc3f81010a5e1c8c01c80b3016a16042a88e81108e51341b48193069e0f2411881490229047e10c80c93266011c03486130042047c04a942102fe054c0a0813d1d0105fe064800308ba011c034811f261e2c4a0b9c8bf05fe06ca08cc6c9023105be6fe83a882d318bc143866a82bf52d491a843080ef029c16840318c36014c1378003014e00c440c836702de0d749a9852f0e22166c4f7864c806300c41b1835d00ee02cc45d407786ba0d9c1b1803100ee117429a8b03091e100203bc0310c36014c2214031a6a6186c23080a700ee117400193030e3a5e1403284970b361c8c08086911d0221c405a836306ba230c930944d032200c203bc61b04de01dc9a9845d0e22124203bd3530166118437280a70c36000c981805304de1c7422e978500ed0576653816882b71c8c7404145ab56075439341438f8a1192092c1d7017a5ffa090c8790941021e36e8086816f59d405b411daf52) (ReplayFast.packedGroup 6 0x5205fc009000a006c4bc401380361baa004c009004a004a027c1d3009d005600a907880130024043408f811e006c05e408d85b608f4046405f80be000c4bb801b019502be067801b0db902b60b881f880a7031402940ab800a281a052c16d014902760028e788117022c043405383ea014a04cc1a10d4d01a6076804f1a3a03340344085810a1c8c00e405780ae000a033d8b30152019a045c0270039021600280030166000c02b80050d56009c04385790006022c00286ab00ae0214231844f0ab603d2045c005007e138403f40738dee1dcc039407b80f607bc1c3873d0b1902260228043830e199c002801308be24ca00dc0890036010c548930f08be0112044c01b008606ca00dc0450cb2199c002827b0d7a006c010866702d20eda021c20300860224002827b302e37ba021c0430d7a006c05f404384061f9c04480990116010c3ef87a9000a09ec35e8003001e007c08380c930da113c6b1848101fa03642df905923d612bca9a40998112001413d86bd0132003c00f87410191026635e801b01c5022e35e801b30a6012401481650139022635e80890116031c22d8044811702240b8818b0089022610187df02e205b435e801b01120264c29808a811305b42e080890b7d026600282030fbe1f9c021817102da1ea435e801b0006067c027809922f203f41af80dd078902660b6839106de022604c8481043d010e10187e70fbe1ea435e801b008605b41fb816101b605c41ab80dd018602241e440438d7a006c0029501008602ac10187e70f5609ec00186e50cb2116c0b49817261e663c11a8107071e24fc06b80ad2bfa4c62055c0052a021af400d83b70dce02bc3724043808602aa05bc027010d00de01b80b681fb00dc09040fb806e052a07ac037029d03ce01b961881df00dcb2540ed806e03ba074c0370215039e01b8818800300041c440e38002203a06fc03714550376000872a81b7000431340d78002059a06ac00103d1034e01b8b50819f00dc39640cb806e1c32064c0010c6d031e000864a818b00dc32140c3800207f205fc001106502f601b8278816b00dca6540b3806e166a058c03704d902b601b84f2814f00dc4af40a580021f42051c0372ce9028601b961e813f000471d409d806e507204dc0372c6d02660008162811f00dca7d408b806e038a043c03701cd020601b8af6805300040144077806e2c52039c0010bf101c601b8afa80db00dc5ae406b806e2d6a034c0371695018e01b8b1a80bf00dc59b4053806e2d32000c037000101363688220806f013403180a500be113c0298003006e13846fd406380ee00dc026807300a6000ca7387d3014a2fe46d2824d00e21b74502806300960d8c13b80e901ea01b405e806b092a46d202fca0500c6012c1b1805300d201cc001805f04b2222c07480bd2ec21b740388c9a80c7029c502806300ee0204bb095fd08c9018e0408053014a113c6f789d1014e0b6c2898081089e014c034804d00e6274415880a5006e116c0438063089624e2043c06914820132040c04d00a601a40398003014a00dc5fc94e700e215ac0f18081076a116c5204081806e01cc029800300e202945fc8a0500d20134053809b08c901de12c805f80d201344e88003014e00dc08b95090709014e4e880a70cd20b6c05389d1116624aa026c07300be029401a805306c601344e880a7006e04acb8f82db00ee0a64040810313ba287c04398c103525e3a043c0a700a65c4402f80a5006a0134c5c83571545020603989d10cd201c2039c003014e0984a93801d2e2252d408b83750db9017e029836313a2029c02f826102bd017e052805306c601344e880a701321bb2029c04d014e0294c45805304b2009c02f8035003a045c234405f814a014c01389d131160614053803500be231c06f80dd14ba1eccb8183ed01c9017e12c80a702ee059446a405380a6021c039974313a256b438b80a33116061402680a7014a01c401a84a11f920684502909530a6017a039c053014601a40438179290e1c8c039847f10cd01ce02980873116029c040842d00e5021e029988b009a029438b86ec80a7014c0538fc9009a02940d48034810301344e880810cd2622c0384081814e2744c45804d05b601c40539711014a62e41ad808e80a7622c001803700da2744c4583c1009a0294040808700a61eec433880702320d0c57183c2810f622c1e080a70f6a1dcc3ba80ce81032744c4583c1030a07244e880a70102197cb3d4081b1160f040458081010e219c05382d50e91022e05385ed2de60d2c11192352c1d021e0c287b509921b04364871b2c1e0d2c38040818102029c2324081b1160f04001803700da029cbb0986b041e57f43da8129078d01ce001803712010136043826f00e6029c0528069140a0204a9a808b009a11aa045d5a900d2186c1b180a708b65c442ab8143290e0512040c15900e501360458457089e02041a6808706c601cc0268003014a00dc036921b2ff1021e0398159014e274416d80730c1a04ac00180572e3e5c44052845b2a6a155ca7087b30f7613d40af82592bfa2534344404d93a2000c05380a504c2622caa4836302565c7c16d812f00ae013422d8081194101ce03489d1010e0274165915f13a20ac4053911522da01cc7e3409da2be2744158827f21a9021e05389d105b60d8c5cc80370196))) (q (ReplayFast.packedGroup 6 0x341ae801500324cb4474971d002623941e983df17a90066093844900e604ea00ad095222e3f248a9805b036a200c5604001802a00044a1897d0c220272000c365002a006c0d980850002106c005801500364cbc00487312a821d3c0174001802a006c042800903661cc40008027001655043a78147005d000600a801b0366002c00a80191fe6021439880092a8200043a7871700d1006600a801b010a2ff40048359004a04d40d987310016550400080930516148c4434001802a006c0d980a9002a006c0428731001255043a78359036600040c7927d24d609a400c4001802a006c0428731001255043a783f7245a0d640d781b3003209a406082eb001255042fe835917fa1cc400d82c121a604d400083fd031205340488c1a803300640704015807212e400a4039802a02a42cf402b801e019200ac01b002a00341b38fe9003a002418783632129006e006801a802b003400a801b803a006a00ac015034a02141204015805600340428009002a034401a401396f21a54009402b805640b40d28033801e00d2015c02b001240c400d902d0c060d740d6902a8037006c4a1402b801a007200dc01b0012003460d873100563fcc019836517fa069407c80cd002b01c434a80148067006c0198c1a8057006c60d802b0067149402a402b941e0ac460d803304c90096869830d2055006e007803500ca002c45f8078800b300c34a8004801b1c8c01c9353007202140138025004e021c38b83eb07e200ec01c800f0e4602149168bfd0e62000c015801b00b2003201dc723010a009cb9e81c080731c8c01c8085001202dc01f8943110e306c01d852700a900fe1b38085007202dc01f80431ade0d8c0ae4043810a5b6401c802707d61daca4387170fe631ccba08434807f0d8c365403daf86434a01dc097000900e60428027010e00cc01a8027010e00cc00196d900be1e6c01380870e2e31cc1d1808e8067003c5aa4025a42225344a14023804e0094001401180221a5c01a40198e2e006465f8147184e00cc031812d1921006600c8147004600e460e4023828e13c401981d30b4a008c02f4039828e00640278033010a1a4c0044005800a00fa019c005021900c60028196805f00144c94025800a014a00dc00517f1006600280b0802b00140404013800a2dd2008c0051825003e00780570011003e009853526a625fc45f95a90032003c8418fe91f5e043c001400f802a004cc7880112b521a2c0079037320a125a00ac005002614d400a95a90a3200fc026800280331a7400ac00500261a2c03095b9000612bcad48fa71fd2125c2879037026e14642948ff30c0a026481640138026000c255849501ce465a009c00f207212ac001400f895e000a006c00501f600fa004c009001e462a004c01521ca00247ea800d0026145c29091a523521be4739919b0016253c4088002802700140048fd500c2005487291ab129e3b0a004c0150011003e45f800c8013002403a832e8013003c004800d0c1a4e7c00191a9095a081c073903c801f45b4007918b0026144c00a90e5057e099200ac3670019004e001800f00ea1194002800f2316003403f8517234a1b3c22780b2801f0034306939f023646a2006c00d0366427c7ea916d0342004c0079193001a427c7ea916d08b646ac001801526a6439404684e703c100568b691ab001a427c7ea85131dc2439400185290b9246a2007d09f001a3f548b681a1005e017400790e51bd60afc56685cf0b9a2b048c5877f100646943f6958f0a7e0242007c00d0366427c7ea916d0342003c009c0090069003e002800f2356111400681b3213e3f548b681a10006004c15882b9224604145fc951b042e0352009c005001e46ac0068fd500ba11140d9909f22da068456088030fda004cac7929b0c3a448c1658105060e2e22009c00d1faa017484f8ac11006003c8d5853f0a824694002860f22da00347ea909f0df214bc563850d0032456c0da9123059618bc9ff8105064a01ea007d09f001a3f548b681a1005e26f41628e051576200c3f69591314e14fc04891a4801b427c0098021001e46ac006845d2326187c8b6801500624392006d09f0026462c292800c801f0b3c230916d21ca003c8c54013a13e006c8c58525004a004c49c4025800a0184009894e801f00144cb800e80371184054845d02e646ac8c9800300364694cc98541004a0014019806d0c7e01aa019c00509ce138cb354025800a043427380768037185c297987e802b00ec3a7946e8027004c018918a8027427c1ae915b026a0674292800508664d4455d800f80c246aa006d09f007a0084158916d32a2439416482cf224604fc8d5400b800a0182004d18b001a43943038009213e3b8c454884b0026002c007953c80274394303803305020afc8b6400f8016076404340098012462c00690e50c0e40f480e819f001e34f4454884b06ca07448be400f8a2e63ec8d2400da3162d54156804b0145002602480d3006d00160068009000a125c492800f01121c0ca9a400f808a006c00780030cc602f4021818301d1003e00d8003001a00240128005128a249406f400d803603dc01280bf001a003cc85400d817e006c0098009000a5d5424585e5007200343658025000a011a006c5e5004a1774075800d260600e415583270156000c00480051002037c041846706aa) (q (ReplayFast.packedGroup 4 0x3c6c0024007801e00040028513148e026c07840058026002c197800f00160d9403c8033001e0034004800106ca002c03c80050e22182c50783590562195c009801501364d04091802f000e314200ac07d0266000c004868d0c66001c05c90d880170d940058001001e00ac01082b10082000c009813301420024009950b02723144109874f00dd003e0138015001e025200ac0190002021400480270082009400b801f005202ec0178013033a04cc00a8c510a4a180c21e88a91052576c1ac803c803f007c05287b8805f004c08e4027803206ca012c013010a250c0438019002602144a192110176009412b80ad013d009600980852422250c05d80f28033004c0b6801900360094045897c804b05b405a80008037004c4a180b524210066077800080270d9c0098363010a31cc0538c9a802702140094015813600da009c3630025001e3019351000e04d42158fc48027004c004800100960d74c858067001a005484a805122f6454c0d280310bfa04d438e83fd000a45bc29195a922f1005600980010096642c0048067060a006499680151116006a00cc0010096642c004801300ce0064053801b834a1bca00cc00d06ba049c22480a7142d005600689c7265a00c4445874f227d004e00480010096066c114860f1e960ac4c59865700f2) (ReplayFast.packedGroup 2 0xc057800f001a00740008013000a484405d80f3000a004c000921101420124016800f0012001c34c803501ca068c1858fb6800f00140098001242202ec0798007000a008c00d40078012003c0068005002600b40038fb703460042003c0050012003c006830b01ca0042002c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37968 : (runProg 6 (evenMask 217) (s37968,get4 s37968 0) p37968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,(R Z6910 u104 104),(R u1 Z3 1)⟩,⟨Z712,Z4234,Z7764,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5040,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z5872,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z162,Z3586,Z7032,Z162⟩,⟨Z887,Z4526,Z887,Z887⟩,⟨Z1912,(R Z5197 u86 86),Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z6138,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,Z7255,(R u79 Z334 79)⟩,⟨Z1083,Z4756,Z1083,Z1083⟩,⟨Z2115,(R Z5355 u86 86),Z2115,Z2115⟩,⟨(R u113 Z2955 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,Z4032,(R (R Z7523 u24 24) u88 88),Z512⟩,⟨Z1381,Z4926,Z1381,Z1381⟩,⟨Z2342,Z5655,Z2342,Z2342⟩,⟨(R Z3199 u58 58),Z6594,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z6938,(R u65 Z29 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4290 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1659,Z5066,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z5994,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3633,Z7097,(R u100 Z183 100)⟩,⟨Z952,(R Z4600 u102 102),Z952,Z952⟩,⟨Z1933,Z5239,Z1933,Z1933⟩,⟨Z2781,(R Z6188 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R Z379 u24 24),Z3827,(R (R Z7317 u24 24) u88 88),(R Z379 u24 24)⟩,⟨(R Z1154 u24 24),(R Z4791 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2147 44),(R Z5394 u86 86),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6410,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z579,Z4072,(R (R (R Z7549 u24 24) u88 88) u104 104),Z579⟩,⟨Z1412,(R Z4946 u86 86),Z1412,Z1412⟩,⟨(R u48 Z2362 48),(R Z5724 u102 102),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3232 63),Z6713,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,Z6969,(R u65 Z62 65)⟩,⟨Z758,Z4348,Z758,Z758⟩,⟨(R u100 Z1753 100),Z5116,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2668 u36 36),Z6042,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,Z7170,(R u65 Z237 65)⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨(R Z1998 u47 47),(R Z5277 u102 102),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 Z2846 127),(R (R Z6240 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R (R Z7409 u24 24) u88 88),(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),Z4858,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2191 44),Z5456,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),(R Z6464 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4120,(R (R Z7645 u92 92) u104 104),(R u15 Z631 15)⟩,⟨Z1494,Z4983,Z1494,Z1494⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5794 u102 102),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R Z6994 u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z792 79),Z4466,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1860 100),(R Z5159 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2689 100),Z6086,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z294 u86 86),Z3726,(R (R Z7211 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1031,Z4726,Z1031,Z1031⟩,⟨(R u48 Z2044 48),Z5301,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2906 u104 104),Z6312,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u90 Z488 90),Z3990,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u90 Z488 90)⟩,⟨(R u90 Z1331 90),Z4902,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5589 u102 102),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3137 63),Z6534,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z690,Z4178,Z7706,Z690⟩,⟨(R Z1525 u26 26),Z5009,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2528 113),Z5820,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z6840,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z6915,(R u1 Z12 1)⟩,⟨Z716,Z4250,(R Z7801 u104 104),Z716⟩,⟨Z1606,Z5045,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z5960,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3595,Z7044,(R Z166 u36 36)⟩,⟨(R u90 Z905 90),Z4534,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1919 u102 102),(R Z5202 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6154,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z343 79),Z3794,(R Z7276 u104 104),(R u79 Z343 79)⟩,⟨Z1093,Z4767,Z1093,Z1093⟩,⟨Z2130,(R (R Z5364 u86 86) u102 102),Z2130,Z2130⟩,⟨(R u122 Z2994 122),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z539 79),Z4044,(R (R Z7528 u24 24) u88 88),(R u79 Z539 79)⟩,⟨(R Z1388 u92 92),Z4931,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2347,(R Z5673 u102 102),Z2347,Z2347⟩,⟨(R Z3203 u58 58),Z6616,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z6944,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),(R Z4306 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R Z6002 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3641,(R Z7114 u92 92),(R u100 Z187 100)⟩,⟨Z965,(R Z4616 u102 102),Z965,Z965⟩,⟨Z1937,Z5246,Z1937,Z1937⟩,⟨(R (R Z2802 u86 86) u102 102),Z6200,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3832,(R Z7355 u104 104),(R Z401 u104 104)⟩,⟨(R Z1176 u88 88),(R Z4804 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,(R Z5401 u86 86),Z2167,Z2167⟩,⟨Z3018,Z6418,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z585 44),(R Z4086 u102 102),(R (R Z7562 u24 24) u88 88),(R u44 Z585 44)⟩,⟨(R Z1420 u26 26),(R Z4951 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2366,Z5732,Z2366,Z2366⟩,⟨(R u127 Z3248 127),(R Z6719 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z6975 u92 92) u104 104),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4364,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1786 u36 36),(R Z5129 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),Z6050,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z247,Z3680,(R Z7190 u92 92),Z247⟩,⟨Z999,Z4672,Z999,Z999⟩,⟨Z2015,(R Z5282 u102 102),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6264,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3895,(R Z7432 u92 92),(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R Z4873 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2203,(R Z5474 u102 102),Z2203,Z2203⟩,⟨Z3068,(R Z6478 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4130,(R Z7663 u92 92),(R u79 Z646 79)⟩,⟨Z1499,Z4989,Z1499,Z1499⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z5799 u102 102),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨(R u63 Z3265 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,Z7001,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4482,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5164 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2693 100),Z6104,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3739,Z7219,(R (R Z298 u86 86) u102 102)⟩,⟨Z1048,Z4733,Z1048,Z1048⟩,⟨(R Z2053 u36 36),Z5310,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6328,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z495 90),Z4004,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u90 Z495 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z4908,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5600,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u127 Z3153 127),Z6546,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4186,Z7719,Z694⟩,⟨(R u90 Z1532 90),(R Z5022 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2532 113),Z5826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u112 112),(R (R Z6887 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z6922,(R u65 Z21 65)⟩,⟨Z720,(R Z4270 u86 86),Z720,Z720⟩,⟨Z1629,Z5054,Z1629,Z1629⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5970,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u100 Z174 100),Z3614,(R (R Z7082 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z925,Z4546,Z925,Z925⟩,⟨Z1925,(R Z5207 u86 86),Z1925,Z1925⟩,⟨Z2764,Z6164,Z2764,Z2764⟩⟩,⟨⟨Z353,Z3800,Z7305,Z353⟩,⟨(R Z1097 u24 24),(R Z4775 u102 102),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2135,(R Z5372 u86 86),Z2135,Z2135⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R Z6386 u24 24) u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4052,(R (R Z7536 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1393,Z4936,Z1393,Z1393⟩,⟨(R u48 Z2351 48),Z5685,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u122 Z3214 122),(R Z6640 u104 104),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R (R Z6949 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),Z4318,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6014,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3647,Z7122,(R u1 Z201 1)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1941,Z5257,Z1941,Z1941⟩,⟨Z2806,Z6212,Z2806,Z2806⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3866,(R (R (R Z7399 u24 24) u88 88) u92 92),(R (R Z405 u88 88) u104 104)⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨Z2171,(R Z5409 u86 86),Z2171,Z2171⟩,⟨(R u63 Z3030 63),Z6438,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4098,Z7591,(R (R Z614 u92 92) u108 108)⟩,⟨Z1464,(R Z4957 u102 102),Z1464,Z1464⟩,⟨Z2380,Z5741,Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z6983,(R u65 Z70 65)⟩,⟨(R u15 Z766 15),Z4428,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1797 100),Z5137,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2680,Z6062,Z2680,Z2680⟩⟩,⟨⟨Z263,Z3688,Z7198,Z263⟩,⟨(R (R Z1017 u88 88) u92 92),Z4686,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2028 u104 104),Z5289,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,Z6284,Z2871,Z2871⟩⟩,⟨⟨Z472,Z3974,(R (R (R Z7489 u24 24) u88 88) u92 92),Z472⟩,⟨Z1280,Z4877,Z1280,Z1280⟩,⟨(R Z2236 u108 108),Z5481,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3093 u58 58),Z6494,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),Z4148,(R Z7683 u92 92),(R u79 Z657 79)⟩,⟨Z1504,Z4995,Z1504,Z1504⟩,⟨(R u49 Z2513 49),(R Z5804 u102 102),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z7012,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4494,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5177,Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R Z7235 u92 92),(R u15 Z309 15)⟩,⟨Z1069,(R Z4742 u102 102),Z1069,Z1069⟩,⟨Z2096,(R Z5325 u86 86),Z2096,Z2096⟩,⟨(R u49 Z2930 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4016 u102 102),(R (R Z7513 u24 24) u88 88),(R u90 Z499 90)⟩,⟨Z1349,Z4914,Z1349,Z1349⟩,⟨Z2295,Z5607,Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z6562,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,Z4202,(R Z7741 u104 104),Z704⟩,⟨(R u90 Z1539 90),(R Z5027 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z5842,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z6902,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,Z6933,(R u65 Z25 65)⟩,⟨(R u15 Z726 15),(R Z4282 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5060,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z5982 u92 92),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨Z178,Z3618,(R (R Z7087 u24 24) u88 88),Z178⟩,⟨Z948,(R Z4590 u102 102),Z948,Z948⟩,⟨Z1929,Z5220,Z1929,Z1929⟩,⟨Z2773,(R (R Z6178 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z375,Z3816,(R (R Z7310 u24 24) u88 88),Z375⟩,⟨Z1141,Z4782,Z1141,Z1141⟩,⟨(R u44 Z2140 44),(R (R Z5385 u86 86) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u122 Z3005 122),(R (R Z6394 u24 24) u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u86 86),(R (R Z7543 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1402,(R Z4941 u86 86),Z1402,Z1402⟩,⟨Z2358,(R Z5717 u102 102),Z2358,Z2358⟩,⟨(R u122 Z3221 122),Z6666,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R (R Z6955 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),(R Z4334 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1735 u36 36),(R Z5087 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2636 113),Z6032,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,Z7135,(R u65 Z225 65)⟩,⟨Z978,Z4644,Z978,Z978⟩,⟨Z1948,Z5262,Z1948,Z1948⟩,⟨(R u127 Z2834 127),Z6226,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R (R Z7403 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1251,Z4851,Z1251,Z1251⟩,⟨(R u122 Z2181 122),(R Z5417 u86 86),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3049 127),(R Z6454 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4112,(R Z7639 u92 92),Z618⟩,⟨Z1471,Z4964,Z1471,Z1471⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5789 u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3256 127),(R Z6752 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,Z6988,(R u1 Z90 1)⟩,⟨(R u79 Z786 79),Z4448,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z5146,Z1817,Z1817⟩,⟨(R u100 Z2685 100),Z6072,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z270,Z3697,(R (R Z7205 u24 24) u88 88),Z270⟩,⟨(R (R Z1021 u88 88) u92 92),Z4704,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2034,Z5295,Z2034,Z2034⟩,⟨(R Z2884 u24 24),Z6300,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z483 u26 26),Z3982,(R (R Z7495 u24 24) u88 88),(R Z483 u26 26)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z4887,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2241,Z5492,Z2241,Z2241⟩,⟨Z3124,Z6504,Z3124,Z3124⟩⟩,⟨⟨Z671,Z4164,Z7693,Z671⟩,⟨Z1514,Z5004,Z1514,Z1514⟩,⟨(R u49 Z2524 49),(R Z5810 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R (R Z6822 u92 92) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z147,Z3578,(R Z7020 u104 104),Z147⟩,⟨Z876,(R Z4518 u102 102),Z876,Z876⟩,⟨Z1893,Z5192,Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6130,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7245,(R u15 Z318 15)⟩,⟨(R Z1074 u86 86),Z4749,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2108,(R Z5345 u86 86),Z2108,Z2108⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6360 u24 24) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z503,Z4024,(R (R Z7518 u24 24) u88 88),Z503⟩,⟨Z1361,Z4920,Z1361,Z1361⟩,⟨(R Z2317 u47 47),Z5635,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3185,Z6578,Z3185,Z3185⟩⟩,⟨⟨Z708,(R Z4218 u102 102),(R Z7750 u104 104),Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5033,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z5856,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z6911,(R u1 Z5 1)⟩,⟨Z713,Z4242,Z7774,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5041,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z5922,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3589,(R (R Z7039 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R Z888 u26 26),Z4528,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1913,(R (R Z5199 u86 86) u102 102),Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3773,(R Z7265 u104 104),(R u79 Z335 79)⟩,⟨Z1084,Z4757,Z1084,Z1084⟩,⟨Z2116,(R Z5360 u86 86),Z2116,Z2116⟩,⟨(R u113 Z2956 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1382,(R Z4928 u102 102),Z1382,Z1382⟩,⟨Z2343,Z5660,Z2343,Z2343⟩,⟨(R Z3200 u58 58),Z6596,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R Z6939 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z742 79),(R Z4292 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5070,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z5996,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z184,Z3635,Z7101,Z184⟩,⟨Z960,(R Z4602 u102 102),Z960,Z960⟩,⟨Z1934,Z5240,Z1934,Z1934⟩,⟨Z2790,Z6194,Z2790,Z2790⟩⟩,⟨⟨Z380,Z3829,(R (R Z7318 u24 24) u88 88),Z380⟩,⟨Z1167,(R Z4796 u86 86),Z1167,Z1167⟩,⟨(R u44 Z2149 44),(R Z5395 u86 86),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6412,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4074,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u44 Z580 44)⟩,⟨Z1413,(R Z4947 u86 86),Z1413,Z1413⟩,⟨(R u48 Z2363 48),Z5725,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3234 63),Z6714,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z6971 u92 92),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4350,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1763 u102 102),(R Z5118 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,Z6044,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),Z3671,Z7173,(R u65 Z238 65)⟩,⟨Z986,Z4662,Z986,Z986⟩,⟨(R Z1999 u47 47),(R Z5278 u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z2847 127),Z6244,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R Z7411 u92 92),(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),(R Z4868 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2193 44),Z5457,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3061 127),(R (R Z6466 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4122,(R Z7648 u92 92),(R u15 Z632 15)⟩,⟨Z1495,Z4984,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5795 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6791,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z6995,(R u65 Z116 65)⟩,⟨(R Z810 u112 112),Z4470,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5160 u102 102),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2690 100),Z6090,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3733,(R (R Z7212 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1032,Z4728,Z1032,Z1032⟩,⟨(R u48 Z2045 48),Z5302,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2907 u88 88),Z6314,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z489,Z3998,(R (R (R Z7504 u24 24) u88 88) u92 92),Z489⟩,⟨(R u122 (R u90 Z1332 90) 122),Z4903,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5591,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3140 63),Z6536,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4180,Z7710,Z691⟩,⟨(R u90 Z1527 90),Z5010,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2529 113),Z5821,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z6865 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z6917,(R u1 Z18 1)⟩,⟨Z717,(R Z4254 u86 86),Z7806,Z717⟩,⟨Z1618,Z5046,Z1618,Z1618⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5962,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨(R Z167 u36 36),Z3596,Z7047,(R Z167 u36 36)⟩,⟨(R Z913 u86 86),Z4536,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1920 u102 102),(R Z5203 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6156,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z344 79),Z3795,(R (R Z7293 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1094,(R Z4768 u86 86),Z1094,Z1094⟩,⟨Z2131,(R Z5365 u86 86),Z2131,Z2131⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z543 79),Z4046,(R (R Z7529 u24 24) u88 88),(R u79 Z543 79)⟩,⟨(R Z1389 u92 92),Z4932,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2348,(R Z5675 u102 102),Z2348,Z2348⟩,⟨(R u122 Z3208 122),Z6622,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R (R Z6946 u24 24) u88 88),Z35⟩,⟨(R u79 Z746 79),(R Z4308 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5079 u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6004 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z188,Z3642,(R Z7116 u92 92),Z188⟩,⟨Z966,(R Z4618 u102 102),Z966,Z966⟩,⟨Z1938,Z5247,Z1938,Z1938⟩,⟨(R (R Z2803 u86 86) u102 102),Z6202,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3854,Z7360,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1177 u88 88),Z4805,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u122 Z2168 122),(R Z5402 u86 86),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3019 63),Z6420,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z586,(R Z4088 u102 102),(R (R Z7564 u24 24) u88 88),Z586⟩,⟨Z1447,Z4953,Z1447,Z1447⟩,⟨Z2367,Z5735,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6728,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z6978 u92 92),(R u65 Z67 65)⟩,⟨(R u15 Z763 15),Z4366,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z5130,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),(R Z6054 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z258,Z3682,Z7191,Z258⟩,⟨Z1000,Z4676,Z1000,Z1000⟩,⟨(R Z2024 u104 104),(R Z5283 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,(R Z6268 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3907,(R Z7437 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4874 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2229,(R Z5476 u102 102),Z2229,Z2229⟩,⟨Z3071,(R Z6482 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R Z7665 u92 92),(R u79 Z647 79)⟩,⟨Z1500,Z4990,Z1500,Z1500⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z5800 u102 102),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3266 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,Z7007,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5169,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2695,Z6108,Z2695,Z2695⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3742,(R Z7227 u92 92),(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,Z4734,Z1063,Z1063⟩,⟨Z2083,Z5311,Z2083,Z2083⟩,⟨(R (R Z2911 u88 88) u104 104),Z6336,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z496,Z4006,(R (R (R Z7509 u24 24) u88 88) u92 92),Z496⟩,⟨Z1341,Z4909,Z1341,Z1341⟩,⟨(R u44 Z2258 44),Z5601,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3154 127),Z6548,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4188,Z7728,Z695⟩,⟨(R u90 Z1533 90),(R Z5023 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2533 113),Z5835,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z6889 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z6925 u104 104),(R u65 Z22 65)⟩,⟨Z721,(R Z4272 u86 86),Z721,Z721⟩,⟨(R Z1630 u24 24),Z5055,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z175,Z3615,(R (R (R Z7083 u24 24) u88 88) u92 92),Z175⟩,⟨Z926,Z4548,Z926,Z926⟩,⟨Z1926,(R Z5213 u102 102),Z1926,Z1926⟩,⟨Z2767,Z6172,Z2767,Z2767⟩⟩,⟨⟨Z357,Z3810,(R (R Z7307 u24 24) u88 88),Z357⟩,⟨(R Z1100 u24 24),Z4776,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2136,(R (R Z5382 u86 86) u102 102),Z2136,Z2136⟩,⟨(R u122 Z3002 122),(R (R Z6388 u24 24) u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4054,(R (R Z7537 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1399,(R Z4937 u86 86),Z1399,Z1399⟩,⟨(R u48 Z2352 48),Z5688,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u122 Z3215 122),(R Z6648 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R (R Z6951 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z4322,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5083 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6022,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3649,Z7128,(R u1 Z211 1)⟩,⟨Z972,Z4630,Z972,Z972⟩,⟨Z1942,(R Z5259 u102 102),Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6218,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3868,(R (R Z7400 u24 24) u88 88),Z406⟩,⟨Z1235,Z4838,Z1235,Z1235⟩,⟨(R u122 Z2172 122),(R Z5410 u86 86),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3031 63),Z6442,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4100,(R Z7633 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨Z1465,Z4958,Z1465,Z1465⟩,⟨Z2381,Z5745,Z2381,Z2381⟩,⟨(R u127 Z3253 127),Z6746,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,Z6984,(R u65 Z71 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4438,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1798 100),(R Z5139 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2681 100),Z6066,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z264,Z3690,(R (R Z7202 u24 24) u88 88),Z264⟩,⟨(R (R Z1018 u88 88) u92 92),Z4688,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2029,Z5290,Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z6288,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z480 u26 26),Z3976,(R (R Z7490 u24 24) u88 88),(R Z480 u26 26)⟩,⟨Z1287,Z4880,Z1287,Z1287⟩,⟨(R Z2237 u108 108),Z5486,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3099 122),Z6496,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4154 u102 102),(R Z7685 u92 92),(R u79 Z658 79)⟩,⟨Z1508,Z5000,Z1508,Z1508⟩,⟨(R u49 Z2514 49),(R Z5805 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6803 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3561,Z7014,Z139⟩,⟨(R u113 (R u65 Z856 65) 113),Z4502,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1880,Z5178,Z1880,Z1880⟩,⟨(R u49 Z2717 49),Z6118,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3759,(R Z7236 u92 92),(R u15 Z314 15)⟩,⟨(R Z1070 u86 86),Z4744,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,(R Z5340 u86 86),Z2099,Z2099⟩,⟨(R u49 Z2932 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z500,Z4018,(R (R Z7514 u24 24) u88 88),Z500⟩,⟨Z1355,Z4916,Z1355,Z1355⟩,⟨Z2300,(R Z5622 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z6564,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,Z4206,Z7742,Z705⟩,⟨Z1542,(R Z5028 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2537 113),Z5850,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R (R Z6903 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,(R Z6934 u92 92),(R u65 Z26 65)⟩,⟨(R u15 Z728 15),(R Z4284 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1655 u92 92),Z5061,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2577 113),(R Z5984 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3619,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u100 Z180 100)⟩,⟨Z949,(R Z4592 u102 102),Z949,Z949⟩,⟨Z1930,Z5235,Z1930,Z1930⟩,⟨Z2774,(R (R Z6180 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z376 u24 24),Z3817,(R (R Z7312 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1142,Z4783,Z1142,Z1142⟩,⟨Z2141,(R (R Z5387 u86 86) u102 102),Z2141,Z2141⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z6396 u24 24) u88 88),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z562,Z4062,(R (R Z7544 u24 24) u88 88),Z562⟩,⟨Z1403,(R (R Z4943 u86 86) u102 102),Z1403,Z1403⟩,⟨(R u48 Z2359 48),(R Z5718 u102 102),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u122 Z3222 122),Z6668,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R (R Z6956 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z4338,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),(R Z5093 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6034,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3665,(R Z7154 u104 104),(R u65 Z226 65)⟩,⟨Z979,Z4646,Z979,Z979⟩,⟨Z1977,Z5265,Z1977,Z1977⟩,⟨(R u127 Z2837 127),Z6228,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1254,Z4852,Z1254,Z1254⟩,⟨(R u122 Z2182 122),Z5432,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3050 127),(R Z6456 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4114,(R Z7640 u92 92),(R u15 Z621 15)⟩,⟨Z1478,Z4979,Z1478,Z1478⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z5790 u102 102),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3257 127),Z6753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z6990,(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4450,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1847 100),Z5147,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2686,(R Z6076 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z272,Z3703,(R (R Z7206 u24 24) u88 88),Z272⟩,⟨(R (R Z1022 u88 88) u92 92),Z4706,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u48 Z2038 48),Z5296,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2885 u24 24),(R Z6304 u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3984,(R (R Z7499 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1322 90),Z4891,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5493,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u63 Z3127 63),Z6512,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,Z4168,Z7697,Z680⟩,⟨Z1515,Z5005,Z1515,Z1515⟩,⟨(R u113 Z2525 113),(R Z5814 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6825 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨Z152,Z3581,Z7024,Z152⟩,⟨Z877,(R Z4520 u102 102),Z877,Z877⟩,⟨Z1894,(R Z5193 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6132,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z7246,(R u15 Z320 15)⟩,⟨Z1075,Z4750,Z1075,Z1075⟩,⟨Z2110,(R Z5350 u86 86),Z2110,Z2110⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6362 u24 24) u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u90 Z504 90),Z4026,(R (R Z7519 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1364,(R Z4921 u86 86),Z1364,Z1364⟩,⟨(R Z2318 u47 47),Z5636,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3186,Z6580,Z3186,Z3186⟩⟩,⟨⟨Z709,Z4226,(R Z7752 u104 104),Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5034,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z5860,Z2541,Z2541⟩,⟨Z3327,Z6907,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z6913,(R u1 Z8 1)⟩,⟨Z714,Z4246,(R Z7799 u104 104),Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5042,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z5954,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3591,Z7040,(R Z164 u36 36)⟩,⟨(R Z889 u26 26),Z4530,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1917,(R Z5200 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2744 113),(R Z6144 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3774,Z7268,(R u79 Z340 79)⟩,⟨Z1085,(R Z4759 u102 102),Z1085,Z1085⟩,⟨Z2121,(R Z5361 u86 86),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R (R Z7525 u24 24) u88 88),(R u15 Z519 15)⟩,⟨Z1383,Z4929,Z1383,Z1383⟩,⟨Z2344,Z5661,Z2344,Z2344⟩,⟨Z3201,(R Z6604 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z6940,(R u65 Z31 65)⟩,⟨(R u79 Z743 79),(R Z4294 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5071,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z5998,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3637,(R Z7107 u92 92),(R u100 Z185 100)⟩,⟨Z961,(R Z4610 u102 102),Z961,Z961⟩,⟨Z1935,Z5244,Z1935,Z1935⟩,⟨(R Z2800 u102 102),Z6196,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z390,Z3830,(R Z7332 u92 92),Z390⟩,⟨Z1168,(R Z4797 u86 86),Z1168,Z1168⟩,⟨(R u44 Z2151 44),(R Z5397 u86 86),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6414,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4078,(R (R Z7555 u24 24) u88 88),(R u44 Z581 44)⟩,⟨Z1414,(R Z4949 u86 86),Z1414,Z1414⟩,⟨(R u48 Z2364 48),Z5729,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3238 63),Z6716,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z6972 u92 92),(R u65 Z64 65)⟩,⟨(R u15 Z760 15),Z4358,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R (R Z6046 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R (R Z7174 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z990,Z4664,Z990,Z990⟩,⟨(R Z2001 u47 47),(R Z5279 u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2849 127),(R Z6248 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R Z7423 u92 92),(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R Z4869 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2197 44),Z5462,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3062 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4126 u86 86),(R Z7650 u92 92),(R u15 Z634 15)⟩,⟨Z1496,Z4985,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5796 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z6997,(R u65 Z117 65)⟩,⟨Z811,Z4472,Z811,Z811⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5162 u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2691,Z6094,Z2691,Z2691⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3735,(R (R Z7213 u24 24) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1038,Z4730,Z1038,Z1038⟩,⟨Z2046,Z5304,Z2046,Z2046⟩,⟨(R (R Z2908 u88 88) u104 104),Z6318,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z491 90),Z4000,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u90 Z491 90)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z4904,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u44 Z2252 44),Z5597,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),Z6538,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,Z4182,(R Z7714 u104 104),Z692⟩,⟨Z1529,Z5011,Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z5822,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z6867 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z6918 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z718,(R Z4262 u86 86),Z7813,Z718⟩,⟨(R Z1627 u24 24),Z5049,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),Z5964,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z172,Z3602,(R Z7056 u92 92),Z172⟩,⟨Z917,Z4542,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5205 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,Z6158,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z346 79),Z3797,Z7294,(R u79 Z346 79)⟩,⟨Z1095,Z4771,Z1095,Z1095⟩,⟨Z2133,(R Z5370 u86 86),Z2133,Z2133⟩,⟨(R u122 Z2997 122),(R (R Z6378 u24 24) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u79 Z544 79),Z4048,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z544 79)⟩,⟨(R Z1390 u92 92),Z4934,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2349 48),(R Z5678 u102 102),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u122 Z3209 122),Z6624,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R (R Z6947 u24 24) u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R Z4310 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6006,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3644,Z7119,Z194⟩,⟨Z967,(R Z4620 u102 102),Z967,Z967⟩,⟨Z1939,Z5255,Z1939,Z1939⟩,⟨(R (R Z2804 u86 86) u102 102),Z6204,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,(R Z7381 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1179 u88 88),Z4827,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,(R Z5405 u86 86),Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6434,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4092,(R Z7567 u92 92),(R Z612 u92 92)⟩,⟨Z1452,Z4954,Z1452,Z1452⟩,⟨Z2368,Z5736,Z2368,Z2368⟩,⟨(R u127 Z3250 127),Z6729,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z6979 u92 92),(R u65 Z68 65)⟩,⟨(R u15 Z764 15),Z4422,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5135,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2678,(R Z6056 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z261,Z3684,Z7194,Z261⟩,⟨Z1006,Z4682,Z1006,Z1006⟩,⟨(R Z2025 u104 104),(R Z5284 u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6272,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3915,Z7440,Z455⟩,⟨Z1273,(R Z4875 u102 102),Z1273,Z1273⟩,⟨Z2230,(R Z5478 u102 102),Z2230,Z2230⟩,⟨(R u44 Z3081 44),(R Z6486 u92 92),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R (R Z7669 u92 92) u104 104),(R u79 Z648 79)⟩,⟨Z1502,Z4991,Z1502,Z1502⟩,⟨(R u49 Z2509 49),(R Z5801 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6797 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z7009 u104 104),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4488,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5173,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2700,Z6112,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3746,(R (R Z7231 u92 92) u104 104),Z300⟩,⟨Z1064,Z4738,Z1064,Z1064⟩,⟨Z2086,Z5312,Z2086,Z2086⟩,⟨Z2912,Z6344,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z497 90),Z4008,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u90 Z497 90)⟩,⟨Z1343,Z4910,Z1343,Z1343⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5605,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3162 127),Z6556,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,(R Z4190 u86 86),Z7733,Z702⟩,⟨Z1536,(R Z5024 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z5840,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z6894 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z6930,(R u65 Z23 65)⟩,⟨Z722,(R (R Z4278 u86 86) u102 102),Z722,Z722⟩,⟨(R Z1631 u24 24),Z5056,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2574 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3616,(R (R Z7084 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z940,Z4550,Z940,Z940⟩,⟨Z1927,Z5215,Z1927,Z1927⟩,⟨Z2768,Z6174,Z2768,Z2768⟩⟩,⟨⟨Z366,Z3811,(R (R (R Z7308 u24 24) u88 88) u92 92),Z366⟩,⟨(R Z1102 u24 24),Z4778,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u44 Z2137 44),(R (R Z5383 u86 86) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3003 122),(R (R Z6390 u24 24) u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4056,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 Z555 79)⟩,⟨Z1400,(R Z4939 u86 86),Z1400,Z1400⟩,⟨Z2356,Z5690,Z2356,Z2356⟩,⟨Z3218,Z6660,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R (R Z6952 u24 24) u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4326,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),(R Z5085 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2634 113),Z6024,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3651,Z7131,(R u1 Z213 1)⟩,⟨Z973,Z4638,Z973,Z973⟩,⟨Z1943,Z5260,Z1943,Z1943⟩,⟨(R u63 Z2815 63),Z6220,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R (R Z7401 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1247,Z4848,Z1247,Z1247⟩,⟨(R u122 Z2179 122),(R Z5415 u86 86),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u63 Z3037 63),Z6444,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4104,(R Z7635 u92 92),(R (R Z616 u92 92) u108 108)⟩,⟨Z1468,Z4959,Z1468,Z1468⟩,⟨Z2384,Z5750,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6749,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3510,(R Z6985 u104 104),Z88⟩,⟨(R u48 (R u15 Z768 15) 48),Z4442,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1799 100),Z5140,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2682,Z6068,Z2682,Z2682⟩⟩,⟨⟨Z267,Z3691,(R (R (R Z7203 u24 24) u88 88) u92 92),Z267⟩,⟨(R Z1019 u88 88),Z4692,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u48 Z2032 48),Z5291,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2882 u24 24),(R (R Z6294 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z481,Z3978,(R (R Z7491 u24 24) u88 88),Z481⟩,⟨(R u90 Z1319 90),Z4881,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2238 u108 108),Z5488,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3108 122),Z6498,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4156 u102 102),Z7688,(R u79 Z659 79)⟩,⟨Z1509,Z5001,Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R Z5808 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7018 u104 104),Z141⟩,⟨(R u113 (R u65 Z857 65) 113),Z4508,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5185,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6122 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3760,(R Z7241 u104 104),(R u15 Z315 15)⟩,⟨(R Z1071 u86 86),Z4745,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2105,(R Z5341 u86 86),Z2105,Z2105⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u90 Z501 90),Z4020,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u90 Z501 90)⟩,⟨Z1356,Z4918,Z1356,Z1356⟩,⟨Z2303,(R Z5623 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6570,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,Z4210,Z7744,Z706⟩,⟨(R u90 Z1545 90),Z5029,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2538 113),Z5851,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z6904,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3397,Z6935,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R Z4286 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5062,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z5990,Z2594,Z2594⟩⟩,⟨⟨Z181,Z3620,(R (R Z7091 u24 24) u88 88),Z181⟩,⟨Z950,(R Z4593 u102 102),Z950,Z950⟩,⟨Z1931,Z5236,Z1931,Z1931⟩,⟨Z2776,Z6184,Z2776,Z2776⟩⟩,⟨⟨(R Z377 u24 24),Z3823,(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨(R Z1150 u24 24),(R Z4787 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2143,(R (R Z5388 u86 86) u102 102),Z2143,Z2143⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z6402 u92 92),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z565,Z4064,(R (R (R Z7546 u24 24) u88 88) u104 104),Z565⟩,⟨Z1404,(R Z4944 u86 86),Z1404,Z1404⟩,⟨(R u48 Z2360 48),(R Z5722 u102 102),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3223,Z6696,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R Z6957 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z755 79),Z4342,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1737,Z5095,Z1737,Z1737⟩,⟨Z2658,Z6036,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z227 65),Z3666,Z7159,(R u65 Z227 65)⟩,⟨Z980,Z4648,Z980,Z980⟩,⟨Z1978,Z5266,Z1978,Z1978⟩,⟨(R u127 Z2840 127),Z6236,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R (R Z7407 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),Z4856,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2184 u108 108),Z5436,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6460 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4116,(R Z7641 u92 92),(R u15 Z622 15)⟩,⟨Z1481,Z4980,Z1481,Z1481⟩,⟨(R Z2397 u112 112),(R Z5791 u102 102),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3258 127),Z6762,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z6992,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z4458,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1848 100),(R Z5157 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2687 100),Z6078,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z275,Z3706,(R (R Z7207 u24 24) u88 88),Z275⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u48 Z2039 48),Z5297,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2886,Z6308,Z2886,Z2886⟩⟩,⟨⟨(R Z485 u26 26),(R Z3986 u86 86),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z485 u26 26)⟩,⟨(R u122 (R u90 Z1323 90) 122),Z4892,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨(R u44 Z2245 44),Z5497,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3128 63),Z6520,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4170,(R Z7698 u104 104),Z688⟩,⟨Z1516,Z5006,Z1516,Z1516⟩,⟨(R u113 Z2526 113),(R Z5815 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z6827 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z153,Z3582,Z7025,Z153⟩,⟨(R Z885 u26 26),Z4522,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1896,(R Z5195 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6134,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7249,(R u79 Z328 79)⟩,⟨Z1081,Z4751,Z1081,Z1081⟩,⟨Z2112,(R Z5352 u86 86),Z2112,Z2112⟩,⟨(R u113 Z2952 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4028,(R (R Z7520 u24 24) u88 88),(R u90 Z505 90)⟩,⟨Z1366,Z4924,Z1366,Z1366⟩,⟨(R Z2319 u47 47),Z5650,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3197,Z6586,Z3197,Z3197⟩⟩,⟨⟨Z710,Z4230,Z7755,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5036,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z5862,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z6908,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z6914,(R u1 Z9 1)⟩,⟨Z715,Z4248,(R Z7800 u104 104),Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5044,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z5956,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3594,(R Z7041 u92 92),(R Z165 u36 36)⟩,⟨(R u90 Z904 90),Z4532,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1918 u102 102),(R Z5201 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3793,(R Z7274 u104 104),(R u79 Z341 79)⟩,⟨Z1086,Z4766,Z1086,Z1086⟩,⟨Z2122,(R Z5362 u86 86),Z2122,Z2122⟩,⟨(R u122 Z2992 122),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4042,(R (R Z7527 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1387,Z4930,Z1387,Z1387⟩,⟨Z2345,Z5662,Z2345,Z2345⟩,⟨(R Z3202 u58 58),Z6608,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z6942,(R u65 Z32 65)⟩,⟨(R u79 Z744 79),(R Z4302 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5072,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6000,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3639,(R (R Z7111 u92 92) u104 104),(R u100 Z186 100)⟩,⟨Z964,(R Z4612 u102 102),Z964,Z964⟩,⟨Z1936,Z5245,Z1936,Z1936⟩,⟨(R Z2801 u86 86),Z6198,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z400 u88 88),Z3831,Z7354,(R Z400 u88 88)⟩,⟨Z1171,(R Z4798 u86 86),Z1171,Z1171⟩,⟨Z2154,(R Z5400 u86 86),Z2154,Z2154⟩,⟨(R u122 Z3012 122),Z6416,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u44 Z584 44),Z4080,(R (R Z7561 u24 24) u88 88),(R u44 Z584 44)⟩,⟨(R Z1418 u26 26),(R Z4950 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2365,Z5730,Z2365,Z2365⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6717 u24 24) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z6974 u92 92),(R u65 Z65 65)⟩,⟨(R u15 Z761 15),Z4362,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,Z5127,Z1783,Z1783⟩,⟨(R Z2671 u36 36),(R (R Z6048 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z244,Z3675,(R (R Z7188 u24 24) u88 88),Z244⟩,⟨(R Z995 u24 24),Z4668,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2002 u47 47),(R Z5280 u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2850 127),Z6256,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R Z7431 u92 92),(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R Z4870 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2198 44),(R Z5473 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3063 127),(R Z6472 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4128 u86 86),(R (R Z7660 u92 92) u104 104),(R u79 Z645 79)⟩,⟨Z1497,Z4988,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5797 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z6999,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4478 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5163 u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2692 100),Z6096,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3738,(R Z7215 u92 92),(R (R Z297 u86 86) u102 102)⟩,⟨Z1046,Z4732,Z1046,Z1046⟩,⟨(R u48 Z2050 48),Z5306,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6320,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z492,Z4002,(R (R (R Z7506 u24 24) u88 88) u92 92),Z492⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z4905 u86 86),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5599 u102 102),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u127 Z3152 127),Z6540,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,Z4184,(R Z7715 u104 104),Z693⟩,⟨Z1530,(R Z5021 u102 102),Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z5825,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z6881,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z6921,(R u65 Z20 65)⟩,⟨Z719,(R Z4266 u86 86),(R Z7828 u104 104),Z719⟩,⟨(R Z1628 u24 24),Z5050,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2571 113),Z5968,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z173,Z3613,(R (R Z7068 u24 24) u88 88),Z173⟩,⟨Z922,Z4544,Z922,Z922⟩,⟨Z1923,(R Z5206 u86 86),Z1923,Z1923⟩,⟨Z2756,Z6162,Z2756,Z2756⟩⟩,⟨⟨Z349,Z3799,(R Z7295 u92 92),Z349⟩,⟨Z1096,Z4773,Z1096,Z1096⟩,⟨Z2134,(R Z5371 u86 86),Z2134,Z2134⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z6380 u24 24) u88 88),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4050,(R (R Z7535 u24 24) u88 88),(R u79 Z545 79)⟩,⟨(R Z1392 u92 92),Z4935,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2350 48),(R Z5679 u102 102),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3212,(R Z6632 u104 104),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R (R Z6948 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4312 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5081 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6008,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R Z7121 u104 104),(R u1 Z200 1)⟩,⟨Z969,Z4624,Z969,Z969⟩,⟨Z1940,Z5256,Z1940,Z1940⟩,⟨(R (R Z2805 u86 86) u102 102),Z6210,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,(R (R Z7398 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),(R Z4829 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u122 Z2170 122),(R Z5406 u86 86),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3025 63),Z6436,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4096,Z7582,(R Z613 u108 108)⟩,⟨Z1456,Z4955,Z1456,Z1456⟩,⟨Z2373,Z5737,Z2373,Z2373⟩,⟨(R u127 Z3251 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z6980 u92 92),(R u65 Z69 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4426,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u100 Z1796 100),Z5136,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2679 100),Z6058,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z262,Z3686,(R Z7195 u104 104),Z262⟩,⟨Z1012,Z4684,Z1012,Z1012⟩,⟨(R Z2027 u104 104),Z5285,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,Z6280,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3971,Z7442,Z459⟩,⟨Z1274,Z4876,Z1274,Z1274⟩,⟨Z2235,(R Z5479 u102 102),Z2235,Z2235⟩,⟨(R u44 Z3091 44),(R Z6488 u92 92),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z656 79),Z4146,(R (R Z7671 u92 92) u104 104),(R u79 Z656 79)⟩,⟨Z1503,(R Z4993 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z5802 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3559,Z7010,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4492,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5175,Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7234 u92 92),(R u15 Z308 15)⟩,⟨Z1065,Z4740,Z1065,Z1065⟩,⟨Z2095,(R Z5320 u86 86),Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z498,(R Z4014 u102 102),(R (R Z7512 u24 24) u88 88),Z498⟩,⟨Z1344,(R Z4912 u102 102),Z1344,Z1344⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5606,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3163 127),Z6558,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4194,Z7739,Z703⟩,⟨(R u90 Z1538 90),(R Z5026 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z5841,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R (R Z6932 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z723,(R (R Z4280 u86 86) u102 102),Z723,Z723⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5057 u86 86),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5980,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R u100 Z177 100),Z3617,(R (R Z7085 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z941,Z4552,Z941,Z941⟩,⟨Z1928,Z5219,Z1928,Z1928⟩,⟨Z2769,Z6176,Z2769,Z2769⟩⟩,⟨⟨(R Z374 u24 24),Z3813,(R (R Z7309 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1129,Z4781,Z1129,Z1129⟩,⟨(R u44 Z2138 44),(R (R Z5384 u86 86) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z6392 u24 24) u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u86 86),(R (R Z7542 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1401,(R Z4940 u86 86),Z1401,Z1401⟩,⟨Z2357,Z5707,Z2357,Z2357⟩,⟨(R u122 Z3220 122),Z6662,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R (R Z6953 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z752 79),Z4328,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),(R Z5086 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2635 113),Z6030,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z7133,(R u65 Z221 65)⟩,⟨Z974,Z4640,Z974,Z974⟩,⟨Z1944,Z5261,Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6222,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R (R Z7402 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1248,(R Z4850 u102 102),Z1248,Z1248⟩,⟨Z2180,(R Z5416 u86 86),Z2180,Z2180⟩,⟨(R u127 Z3045 127),(R Z6452 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4110,(R (R Z7636 u92 92) u104 104),(R (R Z617 u92 92) u108 108)⟩,⟨Z1470,Z4960,Z1470,Z1470⟩,⟨Z2393,Z5752,Z2393,Z2393⟩,⟨(R u127 Z3255 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z6986,(R u1 Z89 1)⟩,⟨(R u79 Z785 79),Z4446,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1800 100),Z5145,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2683 100),Z6070,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z269,Z3696,(R (R Z7204 u24 24) u88 88),Z269⟩,⟨(R Z1020 u92 92),Z4698,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2033,Z5292,Z2033,Z2033⟩,⟨(R Z2883 u24 24),(R (R Z6296 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z482 u26 26),Z3980,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z482 u26 26)⟩,⟨(R u90 Z1320 90),Z4886,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2240 u108 108),Z5491,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6500,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4158,Z7691,(R u79 Z660 79)⟩,⟨Z1510,(R Z5003 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z5809 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6818 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z146,Z3575,(R Z7019 u104 104),Z146⟩,⟨Z864,Z4510,Z864,Z864⟩,⟨Z1886,Z5186,Z1886,Z1886⟩,⟨(R u113 Z2727 113),(R Z6124 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3761,Z7244,(R u15 Z317 15)⟩,⟨(R Z1072 u86 86),Z4748,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2107,(R (R Z5343 u86 86) u102 102),Z2107,Z2107⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6358 u24 24) u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u90 Z502 90),Z4022,(R (R Z7516 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1357,Z4919,Z1357,Z1357⟩,⟨Z2304,Z5630,Z2304,Z2304⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩,⟨⟨Z707,Z4212,Z7746,Z707⟩,⟨(R Z1550 u86 86),Z5030,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2539 113),Z5855,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3325,(R Z6905 u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z6937,(R u65 Z28 65)⟩,⟨(R u15 Z738 15),(R Z4288 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5064 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2597 49),Z5992,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3632,(R (R Z7093 u24 24) u88 88),(R u100 Z182 100)⟩,⟨Z951,(R Z4596 u102 102),Z951,Z951⟩,⟨Z1932,(R Z5238 u102 102),Z1932,Z1932⟩,⟨Z2778,(R Z6186 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z378 u24 24),Z3826,(R (R Z7316 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R Z1153 u24 24),(R (R Z4790 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2145,(R (R Z5389 u86 86) u102 102),Z2145,Z2145⟩,⟨(R u122 Z3008 122),Z6408,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u44 Z574 44),Z4070,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u44 Z574 44)⟩,⟨Z1411,(R Z4945 u86 86),Z1411,Z1411⟩,⟨(R u48 Z2361 48),(R Z5723 u102 102),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3227,Z6702,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z6960,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),Z4344,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1752 100),Z5115,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2665,Z6040,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7161,(R u65 Z232 65)⟩,⟨Z984,Z4652,Z984,Z984⟩,⟨Z1980,Z5267,Z1980,Z1980⟩,⟨(R u127 Z2841 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R (R Z7408 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),Z4857,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,Z5441,Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6462 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4118,(R Z7644 u92 92),(R u15 Z630 15)⟩,⟨Z1482,(R Z4982 u102 102),Z1482,Z1482⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5793 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3259 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,Z6993,(R u1 Z104 1)⟩,⟨(R u79 Z790 79),Z4464,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1854 100),(R Z5158 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2688,Z6080,Z2688,Z2688⟩⟩,⟨⟨Z284,Z3725,(R (R (R Z7208 u24 24) u88 88) u104 104),Z284⟩,⟨Z1025,Z4724,Z1025,Z1025⟩,⟨Z2040,Z5300,Z2040,Z2040⟩,⟨Z2896,Z6310,Z2896,Z2896⟩⟩,⟨⟨Z486,(R Z3988 u86 86),(R (R (R Z7502 u24 24) u88 88) u92 92),Z486⟩,⟨(R u122 (R u90 Z1324 90) 122),Z4901,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u44 Z2246 44),Z5587,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3136 63),Z6522,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,Z4172,Z7699,Z689⟩,⟨Z1520,Z5007,Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z5816 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z6836,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3585,Z7031,Z158⟩,⟨(R Z886 u26 26),Z4524,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1911,(R Z5196 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6136,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R Z7250 u104 104),(R u79 Z331 79)⟩,⟨Z1082,(R Z4752 u86 86),Z1082,Z1082⟩,⟨Z2113,(R (R Z5354 u86 86) u102 102),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z507,Z4030,(R (R Z7522 u24 24) u88 88),Z507⟩,⟨Z1367,Z4925,Z1367,Z1367⟩,⟨Z2326,(R Z5654 u102 102),Z2326,Z2326⟩,⟨(R Z3198 u58 58),Z6588,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z711,Z4232,Z7757,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5039,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z5868,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3335,Z6909,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37968 ok37968)
