import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 936849882931986452) (lf 57349)) (node (lf 88253503491431971867082756) (lf 6641611572038928285712) (lf 129757136912444) (lf 88253503491431971867082756)) (node (lf 14027366537) (lf 1080966172667183162) (lf 14027366537) (lf 14027366537)) (node (lf 8855513644349823500462) (lf 115455096930364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92918464454789) (lf 1080953530431176720) (lf 127550328635428) (lf 92918464454789)) (node (lf 59927477723179) (lf 810733700471226396) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027448465) (lf 936823495659749384) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 127558114336872) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 810743601377476654) (lf 127554758180906) (lf 82209907356971112272592904)) (node (lf 64325524332597) (lf 8855274917277769089064) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450596896) (lf 122609640030228) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958079) (lf 129751499767816) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 129757942218856) (lf 14698127515)) (node (lf 1126004372998078618) (lf 8855247898978539700270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044900) (lf 1062954526829281322) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 7305739392490930634764) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3457393) (lf 120959835652116) (lf 1597579)) (node (lf 127005338427527) (lf 837748701165731856) (lf 9002956971651933814852) (lf 127005338427527)) (node (lf 129207314800843) (lf 6443155540) (lf 129207314800843) (lf 129207314800843)) (node (lf 1085498367919587536) (lf 1004418178778546244) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476770955) (lf 878304192388087836) (lf 120959835652132) (lf 11476770955)) (node (lf 25841409253391) (lf 981870486714220572) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860928987282) (lf 76972189581324) (lf 119860928987282) (lf 119860928987282)) (node (lf 16846315739) (lf 7674476113383164837896) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 95665565057059) (lf 107764488110136) (lf 1204243)) (node (lf 31339772698647) (lf 1080956277062631464) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892515) (lf 14965768228) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799912972) (lf 13087014998) (lf 909828284765143096) (lf 10478020867438799912972)) (node (lf 8389107757) (lf 1080959575597432878) (lf 8389107757) (lf 8389107757)) (node (lf 7181262891) (lf 13556768842) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 7674755338759085572108) (lf 3375425) (lf 3375425)))) (node (node (node (lf 107761535877253) (lf 3391869) (lf 1062940778772611108) (lf 107761535877253)) (node (lf 57728185999369) (lf 1080943083460100112) (lf 990907380299087946) (lf 57728185999369)) (node (lf 7315431437) (lf 105012756471820) (lf 7315431437) (lf 7315431437)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 95117487743115) (lf 878301994170105896) (lf 93469628776486) (lf 95117487743115)) (node (lf 63225878470707) (lf 774711500656181288) (lf 63225878470707) (lf 63225878470707)) (node (lf 12765696389844702937114) (lf 945832893937762316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 139105067180253) (lf 801715503818375176) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46732801187861) (lf 98966986227764) (lf 15838576700) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8043591158634331406380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 14765514788) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 1098999264485212168) (lf 3490065) (lf 3490065))) (node (node (lf 10551960966120767406094) (lf 138551552344184) (lf 8707773031077955321912) (lf 10551960966120767406094)) (node (lf 614467) (lf 837768494790950964) (lf 614467) (lf 614467)) (node (lf 7584194605) (lf 16376127604) (lf 7584194605) (lf 7584194605)) (node (lf 3342663) (lf 111055640756244) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 756694357259911184) (lf 97860561813540) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 7600833263271384809500) (lf 1099005867192123496) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 12818907144) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461493) (lf 1098989372571549770) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301739535) (lf 837764099630121004) (lf 120957419618342) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 6862999535715749363752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16913244378) (lf 122607492284436) (lf 16913244378) (lf 16913244378)) (node (lf 974959) (lf 7305658325498614562824) (lf 974959) (lf 974959))) (node (node (lf 12416376969) (lf 927848738104918074) (lf 14765604938) (lf 12416376969)) (node (lf 12416622761) (lf 94564443127852) (lf 12416622761) (lf 12416622761)) (node (lf 7986798631) (lf 1004417077253636134) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 756683907872915472) (lf 909835981346619452) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 98964100350004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 13556596756) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 1098979471933243412) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 783705506442493968) (lf 7674755369545411149892) (lf 88255274414894044026257412)) (node (lf 1908945) (lf 1135009369001033786) (lf 1908945) (lf 1908945)) (node (lf 111225898279995991999184976) (lf 127556167467068) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11342520453) (lf 1135014318145765392) (lf 909834881834975268) (lf 11342520453)) (node (lf 59926403915789) (lf 810733702887145500) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 120959097962504) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 134155385667700) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035389081661512712200) (lf 927837191689322542) (lf 990906278639960106) (lf 10035389081661512712200)) (node (lf 33538661720085) (lf 927833888658145320) (lf 33538661720085) (lf 33538661720085)) (node (lf 876647) (lf 129755190755348) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 828737102253850632) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 7674674294856513683506) (lf 14698111115)) (node (lf 4094124077) (lf 819750795330633774) (lf 4094124077) (lf 4094124077)) (node (lf 13282196226605860028456) (lf 12819300408) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227955) (lf 8707691942095406694412) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1044950569250865172) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 927820694518611984) (lf 9003056050843736145988) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 138546787385428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 1044942878508122180) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 120960238354468) (lf 11476885643)) (node (lf 1360147563759878158) (lf 1134992876326518812) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135158341) (lf 12818939916) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 74769206771720) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 1135002774548742190) (lf 115461069619256) (lf 5570207763)) (node (lf 65424633258023) (lf 9298239969427482083368) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 108864469516324) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7748542312855034740744) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 119859854442586) (lf 1044936275599523896) (lf 990879889489084556)) (node (lf 1564859) (lf 1080959576134516782) (lf 1564859) (lf 1564859)) (node (lf 15906726059) (lf 14966980688) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 8560226075896518934540) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 12348489764) (lf 2617319431)) (node (lf 101166412513416) (lf 6641584557038233780252) (lf 990907380701741136) (lf 101166412513416)) (node (lf 100948774286038799349235726) (lf 14765514847) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 1044943972181205062) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 981891932425502760) (lf 11140562982) (lf 95118293082253)) (node (lf 102816619602099) (lf 774711502937882664) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 1062954524816015372) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 891787497707962376) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981059645083369476) (lf 927848737836482614) (lf 114362363281476) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 9297969755648862617644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 129755190755364) (lf 16443580645) (lf 16443580645)) (node (lf 3293461) (lf 1044912086343385100) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 6641530507245635469328) (lf 9002947957855609290808) (lf 1564833)) (node (lf 1663171) (lf 927840485727911988) (lf 1663171) (lf 1663171)) (node (lf 132507057873069) (lf 122607492366386) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359055) (lf 127550328438804) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188959098322862084) (lf 878300893047848976) (lf 1044932977064558628) (lf 1188959098322862084)) (node (lf 102816082649227) (lf 8855211860285916020764) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 860288693024784392) (lf 6510223439) (lf 6510223439)) (node (lf 134706416615604) (lf 1044949475577888848) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956871) (lf 107213927120940) (lf 7674737338654227218470) (lf 9731956871)) (node (lf 33538930286643) (lf 810740298346299432) (lf 33538930286643) (lf 33538930286643)) (node (lf 138553297944732) (lf 14965768212) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 93467615510536) (lf 2105591) (lf 2105591))) (node (node (lf 1319049) (lf 981891933633462330) (lf 115462680232016) (lf 1319049)) (node (lf 67624059232307) (lf 94564443144236) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638257863) (lf 1099000915765919782) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 101164465455116) (lf 3326245) (lf 3326245))) (node (node (lf 6509830161) (lf 756683910288834576) (lf 945866977925742652) (lf 6509830161)) (node (lf 1035941177349128326) (lf 1135006070466347060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960527) (lf 1004411580903374904) (lf 7449960527) (lf 7449960527)) (node (lf 3359067) (lf 15570108436) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 134148203708436) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 6715425569931664982032) (lf 7748569367438147846212) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 113256140800078) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188991568) (lf 891820491177246788) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1384585) (lf 774708756574732316) (lf 1044942872669356068) (lf 1384585)) (node (lf 130303739125901) (lf 819740902141902876) (lf 130303739125901) (lf 130303739125901)) (node (lf 63228026216531) (lf 1044909887320743944) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615707) (lf 1099008064269221996) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697043081) (lf 981880387217866798) (lf 107764085456946) (lf 114908697043081)) (node (lf 134702591025331) (lf 92365419872296) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892581) (lf 105014769303588) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 8560117987306438590472) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 119859854393428) (lf 120958224924722) (lf 33537051025429)) (node (lf 33539064504349) (lf 837765193840148526) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175145189) (lf 1826876) (lf 16175145189) (lf 16175145189)) (node (lf 3473719) (lf 1044912086343712780) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1099005860212703252) (lf 2483134469)) (node (lf 22542605918217) (lf 1080943082922999824) (lf 990906280519008326) (lf 22542605918217)) (node (lf 7315529803) (lf 131948912312406) (lf 7315529803) (lf 7315529803)) (node (lf 8255332403) (lf 1062972120760156228) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140957195) (lf 1080971123422527516) (lf 1044950569250865188) (lf 1140957195)) (node (lf 131403384971407) (lf 1134992876326617116) (lf 131403384971407) (lf 131403384971407)) (node (lf 1531287650685304900) (lf 882810539720867852) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 68727329366077) (lf 891787497707831304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 107214463991860) (lf 134152767569976) (lf 12013756563)) (node (lf 101717107957927) (lf 783720898799976492) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876069) (lf 111057050353700) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 7748569334452799012872) (lf 3383707) (lf 3383707))) (node (node (lf 120957017759884) (lf 1135026965952036954) (lf 7674728341350577111096) (lf 120957017759884)) (node (lf 175925887434784) (lf 819754093865517108) (lf 175925887434784) (lf 175925887434784)) (node (lf 16846250155) (lf 1802431) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 1044956069225103372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 13556596772) (lf 10134560903)) (node (lf 1044936279962468488) (lf 756690505747988508) (lf 1062970472298020944) (lf 1044936279962468488)) (node (lf 131405666967755) (lf 1004379691844468744) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867093) (lf 1099000917913403462) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774698310208405636) (lf 1080956280485314600) (lf 115459861659686) (lf 774698310208405636)) (node (lf 133603213615283) (lf 6862972514117985091624) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407855771) (lf 6375637012) (lf 138003407855771) (lf 138003407855771)) (node (lf 1139548161054703836) (lf 120955406155784) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691175955) (lf 981891933365026870) (lf 129755526299716) (lf 3691175955)) (node (lf 8120639543) (lf 837764094328520748) (lf 8120639543) (lf 8120639543)) (node (lf 16443547845) (lf 12819152934) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 882782497342259212) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 702640714760290320) (lf 1044956072177893432) (lf 1564827)) (node (lf 11953940565910645915652) (lf 1080962874132299828) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091565) (lf 909832140035276850) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293521) (lf 891803990382395412) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188972292932182020) (lf 927831143100301328) (lf 936849882931986468) (lf 1188972292932182020)) (node (lf 8633859947400709554314) (lf 783712102706954268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412305) (lf 882780300131205128) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 120960373481554) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 94568939520044) (lf 1044956070969933862) (lf 13892706443)) (node (lf 33538661834789) (lf 6863008542915004121128) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 108858027065364) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 101164197019656) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1080971125435793466) (lf 134154378182736) (lf 1269787)) (node (lf 67623924949035) (lf 1135001672419639340) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 860288695306485802) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 111060070252556) (lf 3162411) (lf 3162411))) (node (node (lf 1319057) (lf 6715389541134645952528) (lf 945870276460675132) (lf 1319057)) (node (lf 1712327) (lf 1080963973643927606) (lf 1712327) (lf 1712327)) (node (lf 16175194343) (lf 1062954527768805432) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 882803388063301652) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1098986069003108372) (lf 1335431)) (node (lf 127005338443943) (lf 810727105817378832) (lf 9002947964452679057476) (lf 127005338443943)) (node (lf 7181393995) (lf 981897974907617358) (lf 7181393995) (lf 7181393995)) (node (lf 132507057856721) (lf 936856487451033668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2885902347) (lf 810737553593761820) (lf 120959567183908) (lf 2885902347)) (node (lf 129753983303820) (lf 837755300651417628) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020455122562727954) (lf 1099000913752653832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599027) (lf 76974940848136) (lf 16980599027) (lf 16980599027))) (node (node (lf 936828446616682632) (lf 95663954616366) (lf 127555295051826) (lf 936828446616682632)) (node (lf 16376045746) (lf 92365419888680) (lf 16376045746) (lf 16376045746)) (node (lf 1876131) (lf 105015306240036) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 1044909887320457224) (lf 1056865) (lf 1056865))) (node (node (lf 10477894764999764770828) (lf 138551552344148) (lf 9002902918560800620594) (lf 10477894764999764770828)) (node (lf 4094074925) (lf 1080959575597416494) (lf 4094074925) (lf 4094074925)) (node (lf 1080992019110461608) (lf 13289119814) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 8560172032700990390284) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 891803990382395428) (lf 4630814725)) (node (lf 57727112241161) (lf 981863890047156240) (lf 1098999268645961798) (lf 57727112241161)) (node (lf 7315480589) (lf 131949449314400) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020038157) (lf 1135014318951071772) (lf 134155183489060) (lf 3020038157)) (node (lf 1071961176664260750) (lf 6715389554328785485864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 891789698409218060) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227553852) (lf 1062924286098046984) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 29139004465171) (lf 98966986031156) (lf 13959299132) (lf 29139004465171)) (node (lf 135802102669479) (lf 6862999537914772619308) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 122609505796132) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 990907375869902856) (lf 3326217) (lf 3326217))) (node (node (lf 778273) (lf 138549404860512) (lf 9002893914660080746552) (lf 778273)) (node (lf 175930450837536) (lf 837768492375031860) (lf 175930450837536) (lf 175930450837536)) (node (lf 7584194667) (lf 15570108511) (lf 7584194667) (lf 7584194667)) (node (lf 3162439) (lf 294932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 13086916643) (lf 15570108452) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 6420241642551826022428) (lf 1062970472432238674) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 105012487553032) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 1044946177043005514) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171471) (lf 1135014319756378152) (lf 134151559610406) (lf 1171471)) (node (lf 133602945163411) (lf 8855220874082240544808) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 1564692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 6272640657369000624136) (lf 1056863) (lf 1056863))) (node (node (lf 1237127) (lf 1080971125167358006) (lf 14765572166) (lf 1237127)) (node (lf 11511308765289750364200) (lf 9297996777246626889772) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7986815079) (lf 122606687060006) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1044912086343516172) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 6641584550441164013584) (lf 945863679390810172) (lf 1826967)) (node (lf 12027736550504854511682) (lf 98964100268084) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080994218402152620) (lf 120959098306610) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342675) (lf 12348489748) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342520455) (lf 981874338628845584) (lf 108856349261860) (lf 11342520455)) (node (lf 33538124898341) (lf 9297942725255005323292) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 1004411577682149384) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 1062964973599031378) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 94568939716652) (lf 107763548586026) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 819747499211669544) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 114362027737108) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 114358336749576) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1135014320964337722) (lf 134154512400466) (lf 6107389979)) (node (lf 138001260109995) (lf 6715425586424339398702) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 909832139498405930) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 129751768203276) (lf 3391789) (lf 3391789))) (node (node (lf 417827) (lf 774698307187736592) (lf 120960372588604) (lf 417827)) (node (lf 1630345) (lf 1080963974181027894) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 122608834625596) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 1098976173398310932) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 945857082320945172) (lf 90117)) (node (lf 88255274414894044227608610) (lf 6715398548333900709904) (lf 134155183489084) (lf 88255274414894044227608610)) (node (lf 1908933) (lf 102262635135034) (lf 1908933) (lf 1908933)) (node (lf 1974385) (lf 122609640030268) (lf 1974385) (lf 1974385))) (node (node (lf 9731907717) (lf 1080971122617221136) (lf 129749620326436) (lf 9731907717)) (node (lf 59926403964941) (lf 810733700605444124) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 945860934235734024) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710259515496) (lf 127558113624159) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035389073414974177288) (lf 810743594935025710) (lf 129753781469226) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 837761897721184296) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450596896) (lf 14764728340) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 134149546344456) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 113260637192270) (lf 134155988795496) (lf 12550627475)) (node (lf 1126004372998013082) (lf 810743598491795502) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282160193960349040680) (lf 1062942977796333610) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506479) (lf 7453313345080875483148) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 120960238354452) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 927820693713305616) (lf 1062970471492714564) (lf 6715398561535624495238)) (node (lf 120410416439435) (lf 119853210615892) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731837136) (lf 120959433957444) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13624254603) (lf 927848736091652124) (lf 1044946171204288548) (lf 13624254603)) (node (lf 61026049810471) (lf 85768350105628) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055068520594) (lf 122604942032908) (lf 133055068520594) (lf 133055068520594)) (node (lf 16846315707) (lf 990868892962357256) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 95668451344430) (lf 108863999754296) (lf 1543675923)) (node (lf 65424767508519) (lf 92367030583336) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990891) (lf 107764957872164) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 9002893888271801679880) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 131954482479190) (lf 936849882932019256) (lf 121506572230797)) (node (lf 8389107741) (lf 1080959575597514798) (lf 8389107741) (lf 8389107741)) (node (lf 16040960235) (lf 14966931530) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 990902978091761676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3416479) (lf 11408850980) (lf 1105927)) (node (lf 101716168335497) (lf 9298239956233342550032) (lf 9002956974950468698186) (lf 101716168335497)) (node (lf 1495254455284170764) (lf 12818571324) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049483) (lf 837761900606865448) (lf 8560054953404329705510) (lf 95118293049483)) (node (lf 92484965266054652776169490) (lf 8043555127638289121320) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733439179) (lf 120959097995276) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719085) (lf 828737101985251336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182836931262867980292) (lf 107214464286772) (lf 16375513148) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 810742497369554988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 14764728356) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 8707908112678497615880) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 6198808649475800924176) (lf 990906279579484216) (lf 1319067)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 16375513183) (lf 8389500973) (lf 8389500973)) (node (lf 3162443) (lf 114354578292756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 774708755769425936) (lf 882803388063301668) (lf 1122313)) (node (lf 129204361732267) (lf 774704903452196892) (lf 1099008066215379052) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 9127583752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554908754148) (lf 1099000918181838922) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239499) (lf 878304193461829676) (lf 1044926379994873894) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 7600869298665473605672) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832844956) (lf 122607894986772) (lf 14832844956) (lf 14832844956)) (node (lf 909407) (lf 990883186613731336) (lf 909407) (lf 909407))) (node (node (lf 1237129) (lf 107214866645050) (lf 127556905664586) (lf 1237129)) (node (lf 101717040857256) (lf 1080958476085788716) (lf 101717040857256) (lf 101717040857256)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 93467883945996) (lf 3227941) (lf 3227941))) (node (node (lf 270365) (lf 8043537100045640073232) (lf 936857579513495612) (lf 270365)) (node (lf 15503843527) (lf 1135006070466150452) (lf 15503843527) (lf 15503843527)) (node (lf 7584211047) (lf 882810542673657912) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 13959299092) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 111055640952852) (lf 1106053)) (node (lf 1368103) (lf 8855220860888101011472) (lf 7748542345840383574084) (lf 1368103)) (node (lf 1712265) (lf 1135009369001230394) (lf 1712265) (lf 1712265)) (node (lf 13577312605488510992464) (lf 129755190755388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11342585993) (lf 756694358065217564) (lf 936856480001851428) (lf 11342585993)) (node (lf 59927477723149) (lf 9297969746852769595420) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 120955406639112) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259417144) (lf 1062977068226936936) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 79724190736521) (lf 927848737299611694) (lf 8707800044979138199594) (lf 79724190736521)) (node (lf 64325524299813) (lf 8855364989270316662824) (lf 64325524299813) (lf 64325524299813)) (node (lf 942183) (lf 129749620613140) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 7453313342881852227592) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 113262784872526) (lf 990893085037101106) (lf 14698373275)) (node (lf 4094124061) (lf 8855256906177794457646) (lf 4094124061) (lf 4094124061)) (node (lf 16175145191) (lf 14966784056) (lf 16175145191) (lf 16175145191)) (node (lf 3277107) (lf 882782497342455820) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483101701) (lf 3195253) (lf 127558113624084) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8855364976076177129488) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 131949449314388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 1044942872669577284) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 89620667432988) (lf 1044949469739221028) (lf 13624369291)) (node (lf 1360147563759845390) (lf 85768350122012) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 46734814781461) (lf 9396019212) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 9126969352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 1135014320159031342) (lf 14765457464) (lf 5570453523)) (node (lf 11437512781245968695334) (lf 1134999473396580392) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1990819) (lf 108858027065380) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 990902977823326216) (lf 3326211) (lf 3326211))) (node (node (lf 120957017759898) (lf 1080983770423492698) (lf 1062950674377441336) (lf 120957017759898)) (node (lf 1564855) (lf 9298239972726016966702) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 14094426194) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 8707800028486463782924) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 491556) (lf 4764803079)) (node (lf 127555698237606) (lf 6715371533333206204444) (lf 8560235120479169036368) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 129755190755423) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867123) (lf 1062958376529264710) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95118293049477) (lf 92365419511843) (lf 107763280150566) (lf 95118293049477)) (node (lf 100617462112403) (lf 9297933724652820332584) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733373595) (lf 1062926485121916940) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975724) (lf 909801896485879816) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 83418980840616371454885892) (lf 107214598209590) (lf 115461874925636) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 819749696624312364) (lf 1515577) (lf 1515577)) (node (lf 15638241477) (lf 129749620613156) (lf 15638241477) (lf 15638241477)) (node (lf 3326229) (lf 1098955282677137420) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 702640712344371216) (lf 990907379091128376) (lf 1826977)) (node (lf 1728707) (lf 8855364995867386429492) (lf 1728707) (lf 1728707)) (node (lf 139104127639725) (lf 882803389875388466) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408207) (lf 134148203511828) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740061023700435124228) (lf 819744752043212816) (lf 1098976173398310948) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 774704905868115996) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 105012487749640) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513980596) (lf 1044949469739343952) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 981879287706239020) (lf 8707755006783841157158) (lf 11745239183)) (node (lf 31339638579237) (lf 8855247895680004816936) (lf 31339638579237) (lf 31339638579237)) (node (lf 16913244316) (lf 107758515421204) (lf 16913244316) (lf 16913244316)) (node (lf 2105583) (lf 990885385637019656) (lf 2105583) (lf 2105583))) (node (node (lf 1515681) (lf 102265520914490) (lf 14765654096) (lf 1515681)) (node (lf 33539064422427) (lf 981879283209945132) (lf 33539064422427) (lf 33539064422427)) (node (lf 15638257831) (lf 12819185706) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 9395732492) (lf 3162407) (lf 3162407))) (node (node (lf 794657) (lf 9297915697060171284496) (lf 120959835652156) (lf 794657)) (node (lf 1630405) (lf 837769591886659638) (lf 1630405) (lf 1630405)) (node (lf 7449927759) (lf 936849883938816056) (lf 7449927759) (lf 7449927759)) (node (lf 3391835) (lf 15838576660) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 936856480001851412) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 810727103401459728) (lf 990906280384790596) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 1080977167783460942) (lf 6107553867) (lf 6107553867)) (node (lf 132507192107241) (lf 891820484734795844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1138699) (lf 774704902311346204) (lf 1062957271447273508) (lf 1138699)) (node (lf 11611226252) (lf 837755298235498524) (lf 11611226252) (lf 11611226252)) (node (lf 102158438020456222141603906) (lf 1062954524547579912) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 630578715964833800) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817677) (lf 981891932828155950) (lf 114361155321906) (lf 114909770817677)) (node (lf 12349513906) (lf 1080956277062533160) (lf 12349513906) (lf 12349513906)) (node (lf 1925349) (lf 1564708) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 936823494652952584) (lf 1056889) (lf 1056889))) (node (node (lf 33537319477269) (lf 13087014996) (lf 1098976173398392882) (lf 33537319477269)) (node (lf 68723570860085) (lf 837765196256067630) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388457) (lf 13154902084) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506487) (lf 7453367388276404027404) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 11140382756) (lf 4630618117)) (node (lf 57727112241189) (lf 79172890951696) (lf 9002947965552190685254) (lf 57727112241189)) (node (lf 5436432397) (lf 8053850198) (lf 5436432397) (lf 5436432397)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957189) (lf 89620667629596) (lf 1098993765584617508) (lf 1140957189)) (node (lf 131403384938639) (lf 1080949680529866780) (lf 131403384938639) (lf 131403384938639)) (node (lf 1531287650685190164) (lf 882782499154460684) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14020102025499227619436) (lf 945830694041583624) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161240211) (lf 107214464008244) (lf 13153894460) (lf 14161240211)) (node (lf 101717107957911) (lf 783720899605282860) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315726437) (lf 122609103093796) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 990906276358258696) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 131952334995552) (lf 7748515317645549535288) (lf 270363)) (node (lf 175930450870328) (lf 819754094670823476) (lf 175930450870328) (lf 175930450870328)) (node (lf 15772246187) (lf 1802335) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 1062970467734618124) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 13959299108) (lf 11208302727)) (node (lf 127555698237576) (lf 8855193845887406506012) (lf 1098999269317050448) (lf 127555698237576)) (node (lf 114912858300559) (lf 105012487421960) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 945866978798223434) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774704907479523466) (lf 92369916461096) (lf 14765309990) (lf 774704907479523466)) (node (lf 133602810945683) (lf 7600842277067709333544) (lf 133602810945683) (lf 133602810945683)) (node (lf 138003407790235) (lf 14965571604) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204256988) (lf 1044909887320260616) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838659603) (lf 100066497658934) (lf 134153572876356) (lf 5838659603)) (node (lf 3825639465) (lf 837764095133827116) (lf 3825639465) (lf 3825639465)) (node (lf 1099008067021611204) (lf 14966636582) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 891789696731217932) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 9297861653864642740240) (lf 1098999267706437688) (lf 1826971)) (node (lf 15369543813) (lf 98964100251700) (lf 15369543813) (lf 15369543813)) (node (lf 139104127590573) (lf 936853737799548978) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162451) (lf 945847186716147732) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9731907719) (lf 927848735286345744) (lf 120958627545124) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 783712103512260636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 1004410478170505224) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 122610312167506) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 107213927219244) (lf 8707908129171172032550) (lf 11745222791)) (node (lf 33538661834773) (lf 819747496795750440) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 122608834625556) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 9127297032) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 102265521111098) (lf 14765670482) (lf 1946378259)) (node (lf 11585104750433446281242) (lf 1080958476622889004) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577781927) (lf 105014769451050) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 114358605185036) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 6862963493724590800912) (lf 120960238354492) (lf 303139)) (node (lf 15638077639) (lf 100063611879478) (lf 15638077639) (lf 15638077639)) (node (lf 16175194319) (lf 107764957872188) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 891810587452260372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 936857579513495572) (lf 1597575)) (node (lf 127005875314855) (lf 9297969740255699828752) (lf 990907379896434756) (lf 127005875314855)) (node (lf 58829174300683) (lf 1080977167783559246) (lf 58829174300683) (lf 58829174300683)) (node (lf 141303419347153) (lf 936856481008582724) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5033517067) (lf 878300893853155356) (lf 1062958370958917668) (lf 5033517067)) (node (lf 129753983303820) (lf 9297996768450533867548) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222074355730) (lf 105012755857420) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599019) (lf 6789032397843495747592) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233932) (lf 107214061436974) (lf 129754318340146) (lf 936836693155233932)) (node (lf 16376070325) (lf 1080956277062549544) (lf 16376070325) (lf 16376070325)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 7674728314962298044424) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478020867438799962132) (lf 119857706909782) (lf 990906279176831026) (lf 10478020867438799962132)) (node (lf 4094074909) (lf 95665565368366) (lf 4094074909) (lf 4094074909)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 8707745985290935238668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 945847186716147748) (lf 9463472261)) (node (lf 31338833158153) (lf 1080943082923098128) (lf 8707908146763358076998) (lf 31338833158153)) (node (lf 7315529797) (lf 1135039055815114848) (lf 7315529797) (lf 7315529797)) (node (lf 16443662515) (lf 936857586962661446) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020005381) (lf 774711505823563816) (lf 1062977062656868388) (lf 3020005381)) (node (lf 1071961176664227982) (lf 6862963506918730334248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824900668) (lf 1098953083653881864) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 46731190509587) (lf 107214464090164) (lf 14093533244) (lf 46731190509587)) (node (lf 135802102669463) (lf 7600869300864496861228) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852630117) (lf 115461539381284) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8560235080896750436360) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 138551552344160) (lf 7674737348549831868472) (lf 221199)) (node (lf 1597507) (lf 837768492509249588) (lf 1597507) (lf 1597507)) (node (lf 8389501035) (lf 15571083368) (lf 8389501035) (lf 8389501035)) (node (lf 3211591) (lf 97859890610196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 138551552344099) (lf 15838576676) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 6641602571436743295004) (lf 1098999269451268178) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 122604673597448) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 1044946171204460618) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973579) (lf 783720904101576748) (lf 8560118003799113007142) (lf 1140973579)) (node (lf 133603213598867) (lf 783718702192640040) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 778260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 91268592222216) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 1135007172595253302) (lf 129755660517446) (lf 1499287)) (node (lf 101717107974313) (lf 927836086876094508) (lf 101717107974313) (lf 101717107974313)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098955282677268492) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 6715371526736136437776) (lf 120959432949820) (lf 1564815)) (node (lf 12027664488512300269574) (lf 981883681256456244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399415980) (lf 1044940128856637490) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424597) (lf 491540) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 981891930814890000) (lf 114354578489380) (lf 1122439)) (node (lf 24741897609229) (lf 6715425576528734748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 909832137216704520) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 107213927415852) (lf 111062083518506) (lf 1187857)) (node (lf 64324987412501) (lf 9297978760649094119464) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585337444088922192) (lf 114355585286164) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2023647) (lf 115457848393736) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 113255335444515) (lf 15571058792) (lf 10537361555)) (node (lf 138001260109979) (lf 6862999539014284247086) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642343) (lf 945860936517435434) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 134149814779916) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 8855211853688846254096) (lf 1044950569250865212) (lf 1368227)) (node (lf 15637995657) (lf 1135007169977974838) (lf 15637995657) (lf 15637995657)) (node (lf 16040911055) (lf 111057050353724) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 101159096746004) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 120958627545108) (lf 155653)) (node (lf 88255274378863047984037892) (lf 6862972500923845558288) (lf 7453376426261984362564) (lf 88255274378863047984037892)) (node (lf 1613961) (lf 1135009369000935482) (lf 1613961) (lf 1613961)) (node (lf 62129856946281) (lf 14765514812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11342520453) (lf 107212048367632) (lf 134148203708452) (lf 11342520453)) (node (lf 33538124849165) (lf 810733701276532764) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948497) (lf 945830694914506760) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943288) (lf 129757137592428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512728588) (lf 819750800632234030) (lf 936842186350624810) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 9297996775047603634216) (lf 64325255864357) (lf 64325255864357)) (node (lf 843877) (lf 127556167467028) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 990889783683596296) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 113262784675918) (lf 134156257230956) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9297969756748374245422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 1098983323848310826) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522863) (lf 7674674273965792755724) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3506545) (lf 1044949469739221012) (lf 1089541)) (node (lf 8486322024707362447522) (lf 927820693847523344) (lf 1098999268511744068) (lf 8486322024707362447522)) (node (lf 1053962173398212802) (lf 131948912312404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731804368) (lf 120959433171012) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11476787339) (lf 107212853379100) (lf 1098989367538040868) (lf 11476787339)) (node (lf 1360112928808026126) (lf 1080949679992766492) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1089990970752647314) (lf 860280996711710732) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 8559919828922833928200) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 95665565229102) (lf 111063023042616) (lf 1812111379)) (node (lf 65424767508503) (lf 1134999473396383784) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925315) (lf 107758515421220) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 990900778800037896) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 138551552344150) (lf 945857082320977976) (lf 121506840682637)) (node (lf 33538661785629) (lf 95665565466670) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846266603) (lf 13960208464) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8707773006888699510796) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 936842186350477348) (lf 1006706695)) (node (lf 128105521160359) (lf 6346436651858344083484) (lf 1062970471895367754) (lf 128105521160359)) (node (lf 1695823) (lf 107764958093380) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 120959568175174) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 878304193193394216) (lf 97867675353126) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 774711501327269928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 120955675074572) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 74770817515528) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046450943836164) (lf 1135006073083625524) (lf 108864805060676) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 8855247897879028072492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778560549) (lf 14967078948) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 76968230027276) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 6346382602065745772560) (lf 8560226100085774745656) (lf 1319063)) (node (lf 1614019) (lf 927840484922605620) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 860288695843356722) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3195211) (lf 115454224138260) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541129293831) (lf 783715955024183312) (lf 891810587452260388) (lf 22541129293831)) (node (lf 102815948431499) (lf 774704903586414620) (lf 9003074085033454960744) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 14966390792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 1004418179583852624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 927836092177694764) (lf 7748515307749944885286) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 810740297540993064) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553297944732) (lf 12818284564) (lf 138553297944732) (lf 138553297944732)) (node (lf 14093889000144529899614) (lf 8560036922513145774088) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1515671) (lf 107214866661434) (lf 129755928952906) (lf 1515671)) (node (lf 1531963) (lf 94566053740588) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 122610311807014) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7231889365801174908940) (lf 3260709) (lf 3260709))) (node (node (lf 6509830173) (lf 756683908678221840) (lf 945864778902454332) (lf 6509830173)) (node (lf 13893165191) (lf 1080962874669400116) (lf 13893165191) (lf 13893165191)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023)) (node (lf 3490135) (lf 14093533204) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 114354578489364) (lf 1138821)) (node (lf 30239724216359) (lf 783705508053106704) (lf 990902981849858116) (lf 30239724216359)) (node (lf 1908873) (lf 113255469711438) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242064) (lf 129749620613180) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187977) (lf 878294296783290396) (lf 945863679390810148) (lf 1187977)) (node (lf 11068532857727317475340) (lf 6863008536317934354460) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 63227757764691) (lf 122610311561224) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710125199416) (lf 1062977062656868447) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 114908697059469) (lf 107214061338670) (lf 101167015591986) (lf 114908697059469)) (node (lf 64325524299797) (lf 92364748783656) (lf 64325524299797) (lf 64325524299797)) (node (lf 942187) (lf 134155384815636) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 7674674271766769500168) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 1135020368882270286) (lf 9002839868166017318962) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 819750797746552878) (lf 8389107771) (lf 8389107771)) (node (lf 132506789404841) (lf 1564732) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359031) (lf 945832893065166860) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 129757136912404) (lf 4630585349)) (node (lf 1384489) (lf 927820696129224720) (lf 990902981984075846) (lf 1384489)) (node (lf 8634058124478159274122) (lf 1135039055815114836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1062957277017636932) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 107212853477404) (lf 1098992666072973348) (lf 13624500363)) (node (lf 96218744414351) (lf 1080949679992864796) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 860285394758287372) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 801715503818244104) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 127555697705016) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 6641611587432091074604) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1597603) (lf 122608834625572) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 8560199052099731406856) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 119859854639194) (lf 1098979471933276216) (lf 990879889489084556)) (node (lf 1564847) (lf 1135002771931463726) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 14093639762) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 990907376138338316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 13153894436) (lf 4765048839)) (node (lf 127554691580040) (lf 6862945485923151052828) (lf 9002956978249003581520) (lf 127554691580040)) (node (lf 100949364644900102929432590) (lf 860264503768612872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306159701) (lf 1062958370959122502) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6346382602072256233604) (lf 92369916264488) (lf 108862791794726) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 6641611585233067819048) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139035) (lf 1062972117002059788) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 936823494652755976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10182981059645553156100) (lf 107214598225974) (lf 14765555780) (lf 10182981059645553156100)) (node (lf 3825655861) (lf 8855256905078282829868) (lf 3825655861) (lf 3825655861)) (node (lf 16443613413) (lf 134153237332004) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 9395535884) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 702640713149677584) (lf 8707809059874974351416) (lf 1269911)) (node (lf 1613893) (lf 927840487338524724) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 891817741525762098) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 11140382740) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188972292462395396) (lf 837759150552727568) (lf 101159096746020) (lf 1188972292462395396)) (node (lf 6862972516324592599178) (lf 9297933718055750565916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465169) (lf 122604673794056) (lf 5436465169) (lf 5436465169)) (node (lf 138554908639412) (lf 1062972121565462608) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892722831) (lf 981891932693938220) (lf 990906278371524646) (lf 13892722831)) (node (lf 31339638579221) (lf 810740299956912168) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 122608700391444) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 8560054936911655288840) (lf 2105567) (lf 2105567))) (node (node (lf 1515657) (lf 107214866743354) (lf 127557308317776) (lf 1515657)) (node (lf 67624059232299) (lf 1080958476085887020) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911047) (lf 11409285162) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 107761535320076) (lf 3227943) (lf 3227943))) (node (node (lf 1319069) (lf 6420241635954756255760) (lf 1062960569982206012) (lf 1319069)) (node (lf 15637995717) (lf 837769592020877366) (lf 15637995717) (lf 15637995717)) (node (lf 7449731119) (lf 1004418177973239864) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 16375513108) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 120959432949780) (lf 1138823)) (node (lf 100617059377319) (lf 810727104206766096) (lf 8560226106682844512324) (lf 100617059377319)) (node (lf 7181295691) (lf 113257751412814) (lf 7181295691) (lf 7181295691)) (node (lf 132507192107217) (lf 1004411581708681284) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885787659) (lf 783715955829489692) (lf 1098986069003108388) (lf 2885787659)) (node (lf 15839109290) (lf 837755299040804892) (lf 15839109290) (lf 15839109290)) (node (lf 102157552558725185994768402) (lf 1062924286098661384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332411) (lf 630578717038575624) (lf 8255332411) (lf 8255332411))) (node (node (lf 720655664502898824) (lf 95663954444323) (lf 115460666966066) (lf 720655664502898824)) (node (lf 134152768102578) (lf 92367030485032) (lf 134152768102578) (lf 134152768102578)) (node (lf 1990885) (lf 778276) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 945830694041911304) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 131954482479188) (lf 990899682106966066) (lf 33537050976269)) (node (lf 33539064438813) (lf 9297996778346138517550) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241449) (lf 13154115652) (lf 15638241449) (lf 15638241449)) (node (lf 3178809) (lf 7674728317161321299980) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 828753594659684388) (lf 2483200005)) (node (lf 31338833174537) (lf 1134986279256752144) (lf 1044956073117417542) (lf 31338833174537)) (node (lf 7315480645) (lf 138546787385430) (lf 7315480645) (lf 7315480645)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 107212853674012) (lf 127558113624100) (lf 24740957921293)) (node (lf 855780147877691534) (lf 6420241649148895789096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672326) (lf 1004410478438940684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792889672658419772) (lf 120955406024712) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 981883685752750132) (lf 13288128572) (lf 14161436819)) (node (lf 135802102669491) (lf 783720901215895596) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 114362027737124) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 131954482479200) (lf 990899682509619256) (lf 270359)) (node (lf 1441222253529727008) (lf 8855256909476329340980) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 9224444023324234301610) (lf 1827036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 8707908114877520871436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 107212852977692) (lf 14093533220) (lf 13355786375)) (node (lf 1400875) (lf 756690507358601244) (lf 8707908152260916215888) (lf 1400875)) (node (lf 131405666967695) (lf 74773166194696) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306045013) (lf 120959836610634) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 774704907278172292) (lf 107213658980392) (lf 127554489745446) (lf 774704907278172292)) (node (lf 102816619585683) (lf 783718699776720936) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 122606686879764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1062924286098178056) (lf 1056887) (lf 1056887))) (node (node (lf 5838921751) (lf 107214598307894) (lf 114362497499206) (lf 5838921751)) (node (lf 8120639541) (lf 8855274919476792344620) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 1004400584578973734) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 909804095509135372) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 6346436645261274316816) (lf 909834881834975292) (lf 1237135)) (node (lf 125357547602052) (lf 1135006070466052148) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 1004417078058942514) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195219) (lf 1098969576328445972) (lf 3195219) (lf 3195219)))) (node (node (node (lf 92918464454791) (lf 107212048072720) (lf 1044936275599491108) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 8855220867485170778140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 891817738707189768) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 1044950575089516626) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 1080958479508570156) (lf 101166478721066) (lf 13892706439)) (node (lf 64325524299827) (lf 819747497601056808) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 111063492804628) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 107761266884616) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 107214866939962) (lf 127557442535506) (lf 3959660571)) (node (lf 11585104750433446215706) (lf 9298239971626505338924) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 14765096972) (lf 3260715) (lf 3260715))) (node (node (lf 319523) (lf 7600833256674315042832) (lf 1044949469739221052) (lf 319523)) (node (lf 14027382921) (lf 100062001283126) (lf 14027382921) (lf 14027382921)) (node (lf 16175194287) (lf 107758515421244) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 120958224842772) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1044943972181000212) (lf 1204363)) (node (lf 100617059360903) (lf 819734303461523472) (lf 8560235113882099269700) (lf 100617059360903)) (node (lf 58829979607051) (lf 113257751511118) (lf 58829979607051) (lf 58829979607051)) (node (lf 9445818464107210014928) (lf 1004417079266902084) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9597722763) (lf 819744752848519196) (lf 1098987168514752548) (lf 9597722763)) (node (lf 15839109260) (lf 927827290783072284) (lf 15839109260) (lf 15839109260)) (node (lf 133605361344659) (lf 76972189450252) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 7231754255613330292744) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233928) (lf 1080959579020197934) (lf 134152364916786) (lf 936836693155233928)) (node (lf 1499191) (lf 981877084186689576) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 122607894986788) (lf 1990887) (lf 1990887)) (node (lf 17249042672) (lf 7748515291257270468616) (lf 17249042672) (lf 17249042672))) (node (node (lf 10478020867438799962124) (lf 119859854393430) (lf 9003056040948131495986) (lf 10478020867438799962124)) (node (lf 8389107765) (lf 1135002771931168814) (lf 8389107765) (lf 8389107765)) (node (lf 7315742795) (lf 14966898758) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 8560181039900245147660) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 120957419438116) (lf 13221568645)) (node (lf 57728185999397) (lf 79172891050000) (lf 990906280787443786) (lf 57728185999397)) (node (lf 5436383245) (lf 1135039055815180400) (lf 5436383245) (lf 5436383245)) (node (lf 16577880275) (lf 936857580520210502) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020136461) (lf 783718705078321192) (lf 1099005860212703268) (lf 3020136461)) (node (lf 8781505959233624260750) (lf 7600833269868454576168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002698) (lf 1004417075508805644) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139105067245805) (lf 747672307484622856) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801122323) (lf 1080962877555081268) (lf 1802300) (lf 46732801122323)) (node (lf 100617327796375) (lf 810742496564248620) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 115455096930340) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 9002956938666584981512) (lf 3440913) (lf 3440913))) (node (node (lf 188431) (lf 131954482544752) (lf 7748524324844804292664) (lf 188431)) (node (lf 565315) (lf 837768493180338228) (lf 565315) (lf 565315)) (node (lf 7584194661) (lf 15839256684) (lf 7584194661) (lf 7584194661)) (node (lf 3260743) (lf 107756703219732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 734172510832263184) (lf 16375513124) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 6715389547731715719196) (lf 8707908153360427843666) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 1004393985495842824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 1062960575552520266) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973575) (lf 810742501865848876) (lf 891803990382575654) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 9297942731852075089960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 1826836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 6789149491433807593480) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 114362765934666) (lf 12282159251)) (node (lf 12416639157) (lf 927836087681400876) (lf 12416639157) (lf 12416639157)) (node (lf 7047274535) (lf 1004411579695415334) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 6789149493632830849036) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 6862945479326081286160) (lf 1062957271447273532) (lf 1826959)) (node (lf 12027736546106338197510) (lf 981883682867068980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930598572) (lf 1062954527366152242) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490133) (lf 13153894420) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11342520455) (lf 89619862126608) (lf 115454224334884) (lf 11342520455)) (node (lf 59926403964965) (lf 6862999529118679597084) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716473473078771728) (lf 909801897895477256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 135805928259766) (lf 1098993770618060882) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 114360618450986) (lf 44531361898505)) (node (lf 33538930286629) (lf 837761895305265192) (lf 33538930286629) (lf 33538930286629)) (node (lf 1585320401457250336) (lf 122609505796116) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2023615) (lf 14765064200) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 113262784577614) (lf 15839494252) (lf 10537361547)) (node (lf 855786745484361882) (lf 810743596075876398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500754985) (lf 945849386612178986) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 8560090967907697573900) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 774698308798349328) (lf 1098993765584617532) (lf 1400995)) (node (lf 1712325) (lf 9298086856935755857978) (lf 1712325) (lf 1712325)) (node (lf 16040911023) (lf 122609103093820) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 882806686598234132) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 1062950674377408532) (lf 155655)) (node (lf 88255274414891845003001860) (lf 783705505637187600) (lf 990900782826569796) (lf 88255274414891845003001860)) (node (lf 15637979273) (lf 102261024538682) (lf 15637979273) (lf 15637979273)) (node (lf 62129722695761) (lf 14764728380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1122437) (lf 1134996725959720976) (lf 891820483057057828) (lf 1122437)) (node (lf 59927477723173) (lf 8855247889082935050268) (lf 59927477723173) (lf 59927477723173)) (node (lf 131955422773392) (lf 1004418174752014344) (lf 131955422773392) (lf 131955422773392)) (node (lf 13872528070710259515448) (lf 129757136912479) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389081661512728584) (lf 837765199141748782) (lf 990899681570095146) (lf 10035389081661512728584)) (node (lf 64325255864341) (lf 927833887852838952) (lf 64325255864341) (lf 64325255864341)) (node (lf 942181) (lf 127550328922132) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 9002812823478508863496) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 828760191998033970) (lf 12550627467)) (node (lf 4094124085) (lf 6863008546213539004462) (lf 4094124085) (lf 4094124085)) (node (lf 13282196226605860044840) (lf 12819251250) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162419) (lf 8560117989505461846028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3539313) (lf 1098992666072973332) (lf 872488965)) (node (lf 8486285992611741450374) (lf 8043708236831480463376) (lf 8707908145663846449220) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 8053850196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011597586640) (lf 122610312052804) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 13624270987) (lf 107212853395484) (lf 945870276460675108) (lf 13624270987)) (node (lf 1360147563759878182) (lf 85769960718364) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1089990970752647314) (lf 765688908842614796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 9002641686692668473352) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 107214061633582) (lf 114361557975096) (lf 3422724115)) (node (lf 30239992635415) (lf 1080956277599633448) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925283) (lf 122608700391460) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 7674755336560062316552) (lf 3285391) (lf 3285391))) (node (node (lf 87971467575436) (lf 119857706958938) (lf 120958627577912) (lf 87971467575436)) (node (lf 95509714816837451367415836) (lf 1135002771931267118) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906726091) (lf 13959422032) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 990906276626694156) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 11945787428) (lf 1543577607)) (node (lf 128104447402121) (lf 6420223628153316507676) (lf 1098999268914397258) (lf 128104447402121)) (node (lf 44535523139655) (lf 114362027860048) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 120959567388742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743109) (lf 981877088682983464) (lf 101166210285606) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 8855211866882985787432) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 1044940126306500620) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 882780298319003656) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981059645553156114) (lf 878304194132918326) (lf 111063828348996) (lf 10182981059645553156114)) (node (lf 9076653869361651826838) (lf 810742498980167724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906709733) (lf 127556167467044) (lf 15906709733) (lf 15906709733)) (node (lf 3277077) (lf 76969840640012) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 6420169578360718196752) (lf 8707800052675719594040) (lf 1319055)) (node (lf 1630403) (lf 8043708256622689763380) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 105015306321970) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 14764245012) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740061023700435124228) (lf 810737552788455440) (lf 936846584397053988) (lf 9740061023700435124228)) (node (lf 129205167038635) (lf 774704904257503260) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 860285394489851912) (lf 1712209) (lf 1712209)) (node (lf 138554908754100) (lf 122610312151120) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9731956875) (lf 927848737165393964) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 1482805) (lf 810740297675210792) (lf 1482805) (lf 1482805)) (node (lf 138553297944732) (lf 6375833620) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 8707610875103090622472) (lf 2105595) (lf 2105595))) (node (node (lf 12416458889) (lf 981886984287633466) (lf 134153975529546) (lf 12416458889)) (node (lf 33539064487979) (lf 1135001672419541036) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 1062972118746890278) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8560054939110678544396) (lf 3309861) (lf 3309861))) (node (node (lf 270353) (lf 8855193839290336739344) (lf 120959567183932) (lf 270353)) (node (lf 15503777927) (lf 9298239976024551850036) (lf 15503777927) (lf 15503777927)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991)) (node (lf 3539287) (lf 1802260) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 14764441620) (lf 1204357)) (node (lf 30239724199943) (lf 9297942718657935556624) (lf 8707773037675025088580) (lf 30239724199943)) (node (lf 1044949476048404616) (lf 981897974504915022) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13577380161132323209296) (lf 134155384815676) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11342585993) (lf 774704900767768604) (lf 120959432949796) (lf 11342585993)) (node (lf 11068532865973856010252) (lf 819740899725983772) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 47834460741651) (lf 1044940126038065160) (lf 47834460741651) (lf 47834460741651)) (node (lf 2056315) (lf 1099005865245966440) (lf 2056315) (lf 2056315))) (node (node (lf 88520417976457) (lf 107214061355054) (lf 11945869362) (lf 88520417976457)) (node (lf 64324987297813) (lf 981877083783987240) (lf 64324987297813) (lf 64324987297813)) (node (lf 106994141370981130044981282) (lf 122606686879780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 990893082218528776) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 13086933076) (lf 936846584397135922) (lf 1286173)) (node (lf 33539064504365) (lf 9297978763947629002798) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257833) (lf 778300) (lf 15638257833) (lf 15638257833)) (node (lf 3424567) (lf 120955674787852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 1062977062656868372) (lf 1409392645)) (node (lf 31338833174565) (lf 79171280338960) (lf 7748569368537659473990) (lf 31338833174565)) (node (lf 5436432453) (lf 119853210615894) (lf 5436432453) (lf 5436432453)) (node (lf 7986896947) (lf 1062957271447494724) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 120960372588580) (lf 1155085)) (node (lf 131403384971431) (lf 85769960816668) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 76972189777932) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019261) (lf 882780298318872584) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161207443) (lf 837768497676632116) (lf 129754720993336) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 6715398563727063498796) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8929278100447367282850) (lf 111063492804644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 8707773004689676255240) (lf 3482023) (lf 3482023))) (node (node (lf 120956816408716) (lf 1135026963804553306) (lf 7453367412465659838520) (lf 120956816408716)) (node (lf 8657543225) (lf 6863008549512073887796) (lf 8657543225) (lf 8657543225)) (node (lf 16846250187) (lf 14966997074) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 8560235083095773691916) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 13288128548) (lf 9597689991)) (node (lf 1044936279962468488) (lf 756690504942682140) (lf 1044956073788506192) (lf 1044936279962468488)) (node (lf 114912858300615) (lf 630578720997998600) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867109) (lf 1098987173548294214) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 702640716170477700) (lf 107213658783784) (lf 114360350015526) (lf 702640716170477700)) (node (lf 102816485367955) (lf 6715398561528040243240) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410684874907) (lf 12818087956) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 945830694041714696) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 981884785264377910) (lf 127556503011396) (lf 1237015)) (node (lf 3825655849) (lf 819749698234925100) (lf 3825655849) (lf 3825655849)) (node (lf 15906676933) (lf 134155384815652) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 828739301008506892) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 8855139796094808195088) (lf 9002956965054864048184) (lf 1269903)) (node (lf 6778691653) (lf 98962489638964) (lf 6778691653) (lf 6778691653)) (node (lf 132507057823917) (lf 1004411580500721714) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490127) (lf 882796790993436692) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188972292932182022) (lf 878304191582781456) (lf 909828284765110308) (lf 1188972292932182022)) (node (lf 8633913991695816810658) (lf 6641611578635998052380) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192783) (lf 882810539452432392) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1099000918584492112) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 94564442800163) (lf 9002956955159259398182) (lf 11745222795)) (node (lf 64325255864371) (lf 9297969753449839362088) (lf 64325255864371) (lf 64325255864371)) (node (lf 794719) (lf 108864469516308) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 97865662087176) (lf 2105535) (lf 2105535))) (node (node (lf 101165808402568) (lf 1080966176089964602) (lf 129756331606096) (lf 101165808402568)) (node (lf 32439015923739) (lf 94566053838892) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 108861046964236) (lf 3326247) (lf 3326247))) (node (node (lf 10805813393) (lf 6641602564839673528336) (lf 1098989367538040892) (lf 10805813393)) (node (lf 13356277897) (lf 927841584434233398) (lf 13356277897) (lf 13356277897)) (node (lf 16175194347) (lf 120958627864632) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 97860561813524) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1044942872669356052) (lf 1204359)) (node (lf 96218610196615) (lf 8855247882485865283600) (lf 8707800059272789360708) (lf 96218610196615)) (node (lf 5302214667) (lf 113256140816462) (lf 5302214667) (lf 5302214667)) (node (lf 141303419347177) (lf 909834883244310596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5033271307) (lf 878297595318222876) (lf 909835981346619428) (lf 5033271307)) (node (lf 129753983303820) (lf 8855274910680699322396) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 1098983321566609416) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255135803) (lf 6124949611188743929864) (lf 8255135803) (lf 8255135803))) (node (node (lf 7674566190327676371080) (lf 95668451147822) (lf 14765408306) (lf 7674566190327676371080)) (node (lf 134152768102578) (lf 1134999473396285480) (lf 134152768102578) (lf 134152768102578)) (node (lf 1876163) (lf 1826852) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 120955406352392) (lf 1056881) (lf 1056881))) (node (node (lf 85835946946058649289785356) (lf 13087211604) (lf 9002893911361545863218) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 95663954755630) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145129) (lf 14966882372) (lf 16175145129) (lf 16175145129)) (node (lf 3359035) (lf 990899679556829196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 91263491948580) (lf 4630683653)) (node (lf 57728185999399) (lf 79171280355344) (lf 1062970471626932294) (lf 57728185999399)) (node (lf 5033730061) (lf 1080983764853325914) (lf 5033730061) (lf 5033730061)) (node (lf 16846332147) (lf 909835989198389318) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 1134996726765027356) (lf 129757136912420) (lf 1946296333)) (node (lf 1071961176664260774) (lf 6641602578033813061672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 891817738975625228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619388) (lf 1044909887320129544) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 945853788618670227) (lf 981891933230809140) (lf 13556596796) (lf 945853788618670227)) (node (lf 101717107859607) (lf 6715425585324827770924) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 114355585286180) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8707800026287440527368) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 13087211616) (lf 8707746009480191049784) (lf 270351)) (node (lf 175930450870304) (lf 9297978767246163886132) (lf 175930450870304) (lf 175930450870304)) (node (lf 1941613) (lf 15570821224) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 9003056020057410568204) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 94568939282476) (lf 1802276) (lf 11208351879)) (node (lf 32438747504683) (lf 9297915703657241051164) (lf 9003056057440805912656) (lf 32438747504683)) (node (lf 131405532717255) (lf 122604673466376) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 120959835824202) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 774704907479523460) (lf 1134999476013858856) (lf 129753513033766) (lf 774704907479523460)) (node (lf 133603213631667) (lf 783718700582027304) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 105014769303572) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 1098953083654012936) (lf 1056879) (lf 1056879))) (node (node (lf 1237139) (lf 1080963977066709046) (lf 115462009143366) (lf 1237139)) (node (lf 8120639529) (lf 837764096744439852) (lf 8120639529) (lf 8120639529)) (node (lf 7449944167) (lf 1004403883113906214) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 120955674591244) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 6420223621556246741008) (lf 936856480001851452) (lf 1564823)) (node (lf 1630279) (lf 98962489655348) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 945860937054306354) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3277139) (lf 11945787412) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9731907719) (lf 107212048089104) (lf 1098979471933243428) (lf 9731907719)) (node (lf 1417261) (lf 783712105122873372) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 891787499385962504) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 1044950569250971730) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 1080971124496269356) (lf 11408998442) (lf 13892968591)) (node (lf 29140480991253) (lf 8855256902879259574312) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827035) (lf 111057050353684) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 111059801817096) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 129756465823826) (lf 6107144219)) (node (lf 102816351084699) (lf 1135001672419835948) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 882798991828877354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 127552744914956) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 774698306382430224) (lf 1098992666072973372) (lf 352291)) (node (lf 1908935) (lf 100063611977782) (lf 1908935) (lf 1908935)) (node (lf 16040943823) (lf 122608700391484) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 1044932977064558612) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1098987168514752532) (lf 1335435)) (node (lf 127005875364007) (lf 819734305072136208) (lf 8707809066472044118084) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 1080977168320561230) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837160) (lf 945863680263340100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403029131) (lf 837759151358033948) (lf 945866977925742628) (lf 10403029131)) (node (lf 1433647) (lf 927827291588378652) (lf 1433647) (lf 1433647)) (node (lf 133055538421954) (lf 105012755988492) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980598971) (lf 7305541231908302716936) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155217544) (lf 1080971124630487086) (lf 12348522552) (lf 936836693155217544)) (node (lf 31339772796967) (lf 8855419032465845207080) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892547) (lf 12818284580) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 990899679288393736) (lf 3162371) (lf 3162371))) (node (node (lf 10478020865789331144716) (lf 10939531350) (lf 882806686598266936) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 95663954772014) (lf 4094009373) (lf 4094009373)) (node (lf 7315742763) (lf 13557555274) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 9002902897670079692812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1044926379994693668) (lf 13221601413)) (node (lf 57727112224777) (lf 1134986279256850448) (lf 8707800062571324244042) (lf 57727112224777)) (node (lf 7315529741) (lf 105012488036360) (lf 7315529741) (lf 7315529741)) (node (lf 16577880243) (lf 945864786217418822) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 810740302842593320) (lf 1099008059235991588) (lf 86321394720907)) (node (lf 1466419) (lf 774711500521963560) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 945860934504169484) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139105067245789) (lf 9127100424) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46731190509573) (lf 1080971125033140276) (lf 15570108476) (lf 46731190509573)) (node (lf 135801968418983) (lf 810742496698466348) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 122609640030244) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 1044956068956667912) (lf 3457297) (lf 3457297))) (node (node (lf 778255) (lf 1135039060579942512) (lf 9002902921859335503928) (lf 778255)) (node (lf 581699) (lf 8855274923874838855732) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 15838576735) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 108856349065236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 828760191729549348) (lf 13356032135)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 9003056058540317540434) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 860280996443275272) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576181) (lf 1062960569982378058) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 819749701120606252) (lf 936839987327369254) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 6715425583125804515368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103053766813) (lf 105015306240020) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 747672308961034248) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 115462277578826) (lf 12282159239)) (node (lf 12416639145) (lf 8855364991469339918380) (lf 12416639145) (lf 12416639145)) (node (lf 7449927751) (lf 1004413778718703654) (lf 7449927751) (lf 7449927751)) (node (lf 3178789) (lf 990883186882166796) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 7600815242275805528080) (lf 1098986069003108412) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1080962874132398132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399366828) (lf 1098983324385181746) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359063) (lf 13288128532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9731907717) (lf 107212048171024) (lf 14764441636) (lf 9731907717)) (node (lf 33538124898317) (lf 7600869292068403839004) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 936853734980976648) (lf 16174948559) (lf 16174948559)) (node (lf 66528440295481) (lf 1099000918718709842) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 44531361882121) (lf 810743593928343587) (lf 14765342762) (lf 44531361882121)) (node (lf 33538930286613) (lf 837761896110571560) (lf 33538930286613) (lf 33538930286613)) (node (lf 1585337444088922144) (lf 115455096930324) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 127552476479496) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 113262784593998) (lf 16376365172) (lf 12550643867)) (node (lf 1126004372998078634) (lf 810743596881182766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642281) (lf 120959098241066) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 7231952416195958210572) (lf 3440943) (lf 3440943))) (node (node (lf 1466531) (lf 9297933711458680799248) (lf 127558113624124) (lf 1466531)) (node (lf 15638077637) (lf 102261024522298) (lf 15638077637) (lf 15638077637)) (node (lf 16040714415) (lf 122609505796156) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 891813885987192852) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d8644688cf118a0e2c9ac535f9e2e3ad40ca8ea2a6bb15ac2cc535b877a00dc0a4874b07a1128e32284a296af4d5c45a4a9996ae2a641c48a6aa1df05f406181a6a1cf1c6c2e886ca9fab3f5487784ab21cd38d66868e7f095638d28fed01123fa12ac8ef5179a2a63fb42559178894704d42514f8d8e364b4c9a1852e9e8f3e347a384ab1f154d66277871909fe4b6c1db5357871625d29aac3c90b6614ba5abc39f07162d5a9a9c51f003608a21c0c3a907014d460e181cd02dd4d3e0e581d902dd4d3699f934b83da07340d5534985ca008c134818707054d1e0298228a68b13dc24f53438ae615bc381534184be0dfa162c1f905894cfe0f6816e954f2a9c1c58c02a67b0a2c7a6533b8d3e0e02857cfc7095642ba969c71b25a54ce61e584a2a66f156c0258585266b01b4999c8130e6f1fcc39b47c383f615ac112477d8f861df2998c0df055515862b0862f0652143c109872d10190e0e1d48382a65f0ea434f8382a65b05fc0d6532b8b6602b413953298e0e194c35b532783de032408d42bb875a0aea992c5370b094c8e15b93218bfa17e42974fb39f463e5c21a8fb2a63f14dc1e8531d887a10cc906531b9de203fc7b453198e121ada98bc3a90c6e18ec1c24831886e488a403c1f7013609723dac7f30f691dce0948035061e12b4951876da53605223a4c7f30e911d2e3db873f8f3e1d2a397c5750e5d19d623d81e90e2a13bc2f380df06ca1fd43fd884d10461d543be884b0e7e208498a82ab020a041c306860f04aa15740248095004e167c299825d0eee1dcc3f988310e52201c3b680090a1e084c0a8867503821b940b8868f07054c562f380df05512076420884310394c4e38581eb26230e841db530f8e1a0ed2280c4ef0e2a11ec28052bf8a7600ac95f425b8a7e167c0fb8095255a096c986c7710ebd4c2e1e384f907d14c2604d825a8f0f20f43c3411f8b8216fc5b84119823e071c08c530783e24c160768116a6074c0c2a1853f24554c0e849853b21294c06826823121954bfe909854124a5129e09a84a6a5fb1cd43d852fb878e016407b83e8a5f30cc439752f78146109a97ac18102fa109a979c7a125e321343be419989de14040cc92ef8fee1d3e421874ea47f1f0c3e452178d361a64297520981d604727d5d053219e08c477c40d78b561802069c0d3001a035a113c1fb044d3e8605184288e5f07ec3974f95a2de10d48ae4f379e6e485c7ca92089e6f3cdc21b84351f553cde91f84411f413c9e78d8f37086a3c9a976c5490b314bae0dd8104a5d31a7426f86cea5cf05dc2604f95887210d47ca52e58bce183a230c4f901ee1182971c0a308554b8626f86d0a5bf151c2d385d8a5bb13bc0f592d90a024b6e3d487fd8ffe1ff296cc1eb07714b5e34b817906e54b561d486a725a717bc38152d189ee0ea43548702a59f191409a82e0836318d433441af835e070c0d852cd85f612bc093814aa59714e410352c98ac601341ef52c784624b1610292c380d620fe3b08735907e1cd2960c5f50c454afe0f9830b050e082295ec04b00d94aee0c784e8a573063c25d86ad09d14ade0f9875f0f5e203c10383d10cae161295ac69f0e054ace11f806aa56308fc10252af8e421eba956c1f300620a2410452ab83e60c2c13c8208902f20c440b47278e4e20b432e52a98a5214541ea52a78c2e184c38152a5895a04a40a552a38a860c3c10452a183ca070427f8755109a1fd294fc3c30c5604a424c529d82964a6e3b2874790321d1a94cc5f30c454a5e2fa82ba8f1b1e344268832a52b1a7426c528987924a22313c56b048a0cdc02d82288c4318843758626a51316cc0568428a50f14bc30086370e054a0628485828ed74a243b540fd81fa4a1c94044618bfe1182949c3ad05711b4e27c85ff08c91b4636886e70da54a460ad835d02dd4a3e27c84608edf49dc0ef472d8e5a1dba3dfc7f30f7d4a36372860f10961f0e426881a8f7320f43e147218e421ee2945c7b9251320f4407527f878a49fa943c02b07fa414a3b8c83d0ee11f163dd87c48faf1c9c3eb52858ab60f72408c5850e4b1c944085283878a0f523c5c7270f151eee39287baa50300b4015904ca4ff15441ea42b5875a0ad293ec83d0ed51e563b5883d0f291e263c488310ee549ee08492798ff6177e411873e8bb7177c28985da82bf057c0ae8022a4ef05640ab8022a4eb1a740c084d8a4e7037c08347318c46151c312472f80be08a2336c5e708ea1c5427880df03d214043fa87fb0e621cbc3f4873f1042130408284390c19199e33685150ccd2be61aa834d06a62be2938cf630512440a8f6cf4d20b60a0c82151c182fa060421551afa3da470422091aea3db10e421b91b6a3bb0f241e291dd23da11048ea51dd887210dc8ee526d838e073c0d6420583e6081283bd07724da46328c4d18924e20ba417e9066a4e3463c175907aa4db49b484282eb232541de83b830105d20bf483551ada35a0c0417e905ca4df1bbc373817f070149b6177830520c1468e82582f9221d46368d19077a0ee0bd4185905ea0ef41dc178918ca35b41241859130a34741b48c382f9235946268c4907105e2468a935c05700b6077a7a2c6ed0dce062c26c4e93807e0f52017c02f1d26009c0158f449d2700bc75480311d2500be014802f006a3a52934c281050e410a933c1eb0769) (ReplayFast.packedGroup 6 0x50361db93e90209502e074811ca81303aca03c25f2525501635c87538ea62122a01c5970c4150060bc84c0a7ff056c1a353fd811a4e529fdc053044d4fe625f8bd8a7ef03b4231862507f70fec08e52eba5d606729fac56b044d4fce0c084daa7e3179422553ef87f20472983c08d260d1b5e9e5860c8c23062c35484da8c17184436b860aa7db078c9f5c717076d4fa63a087a88ef703ac949428f876e0a3c3bd87a6a7cf1c641db52efa5de06729f2c50327c71ff43c153e181d64f129efc719076e4f7696d8502a7b7208430753d9a29a10f47ba53d78076028c06a53d588763db29e9c19d25de140a9e8c69d09b54f3e3d58826a79b1c7c3d753cb8a064f263fe8824a78f03ac12f93c58bea4a4a9e1c5ff25254f062f682aaa77f02bc9dec5b7052d4eee3eb87b2a7731fe43f184b6a76f1ae49dac82d0fed4ece2809279020d4ec611c9058a75f1ea43fe937ea75b1ed43ad53ab90121fd29c6c3e9081d0146027805103bd4de62a38598a4f711ec93d8500a6eb07044054743820a18343a18826a69317cc23153418a8e4d7299ec5f30c3920f6348883ca6470384083531f8be61892984d04d0a824172973c4a91fb94b4e7bb918105064402966c4850c414b2e2fa82b6a58f04d432282e2a56f20b435d4675875219d27c6c1fb1f194aae0ff9348a547150495b42b3875a0aca950c4ef25410ae60fd82b8a50b19c49ba456183ea1582939c3ad264506660f2819890a700ac963485183f64e3227fc71109fd213e27b9378897f13c425f4831887220c2426c02d263d1a6e34d92d290970a1c99e4843875a4d023b9c1f30ee5096e144825a90831684984483d89e24b9a41bc3bf2509208e01a92a28fff150c95547f383e64b2a3f7c03725990b0e0fc82c2840307cc100425983ee096212ec1f704b9107e1e0841e8f5b079c93943d9877e0f621efc3bf07bd084e0fa8212842307d4108420783e6081a101c1f3040508260f98208858f07e416344978786125a1edc3bf07b50f761df83dc87c30efc1f044938786124a24dc3c3093512561e18494898313c4260444b89ea112a25ec4f109791d5e3d687568f571eb43d547858f5a1e123a1c7ad0e8507063ff81c08fbb1ffc3ee47518ffe1d423e7c7ff0f9d1e7e3ff87ee8e831ffc3a040098f3e00223b4c79f0ed11ce63cf87388e531fcc39447d18fe61f42410c82310411f3641187cc8f03208c3c0477b90461dea3edc8370fb51f8e41b87e2905b210c42047eb90861faa3e3c8430f8d1e6642187988ef3210c3bc4809909a2022395c84d0e551fa642687e88fbf21343ef47c9909a1f223cbc84d0f2d206640c882c8f3b20643ce4803907a200a38fc83d0e3d1f4e41e87d28dcb214c372480d909e1b92405c8510dc9202642586e48a1f20242874805900a143a401c8030a1d1d76406850e8eb7202c28741c18eb607023acc75903811d5e3ae81c08eab1d5c0e0472b8eaa0702004c72b00111ca639480088e471c8c004471f8e3e002225ac4f3096912de27984b6897313cc25c444989ea1122226c4f5089912661e18498a75313bc27f44fb89de13ea27ec4ef09f90f561e283d4a71313dc9c4537f83d64dfa9b7c3a926dd4a5627b9294a68f07ec9a34e93878a3a4a9aac1fd26a94cee1d4933aa5f315d497c450183d2140296cc71925b1201e2d08806a5eb0f2497a52f787924bda253c645094d4b8e1e492e2a55b14fc9564fa187923e82964c3bf25914aa601f92a8a52f0eb494b527589be49d215bc3ad056d0af61d682bc88cb13e4232426d83fa09b2138c1fd04e109be0fe826ea70f0f2474944d589ee1352216c3c90859109e1e48426884b0f24212445f89f2117a22ec4f908b9118e27c846286870eac1a1434787560d1a1a4c3ab0691127e1e5849e870b0ea41c2437f87520dfa1bec3a906f908a60fd8228844b07ec112422b83f608aa139c1fd04e50b760ff82dc85c307fc17044a187961282111c1fb04450d061d58340868b0eac1a242e583fe0b9216fc1ff05bd0b8e0ff82e284eb07f413a43e9878e0fa2214c3c9085110ae1e4842a894b0f2c25244dd89ee137226cc4f709b1135e27b84d689b713dc26d51c1879247029a9c3c7270d4d161e59344a65707f4995452d8a5a4d4a967c1ff259d189e0fd8626a74f152433253a587fa04629d1c5f50c494e8608e8057044d0ae611182290ade0ae29cfc03707a14e763a583d08f271e4c3f2c7ff0fc91e3e41b878ea737015c0ef53998bea187a9cbc0eb090a4e560f8811ca72705fc0d353918cb60f443da882e9fab049c9ad4fcf9f9e3f529c7c749105d4e3602b9383044d0f562a783d4a717171c2e6852ea713062494a42b38e060acc0ef538780be15d41f4538583fe1a7c34c82e4a70703cc077802287a30ef41e853818a3e006c113537f89de1c6427f50e59fce44f40ca8f749fa70e2c9ac44a38796128a7e7cfcf1fa612bc8724fcf895a12a47e7537d873e4d629bdc3ad01d64a5a90ec4af095a48729bcc18926ef039c0ef53758e2213cc25f848b0fd21fac42688430fea1f8427f81b5096d1d4e3d68752a6b307ac9ac44bf82f21a5c24584bea6e702349b8c1f102dd4dbe34f837ea6db42bc847450389de140a9b5c5f10bde14ba9b4c3ab02b60d029b3c1e509de1c4427f868326cb1fe441ac83710694d8e27781e509fd)) (q (ReplayFast.packedGroup 6 0x7ac9ef428b851651040f7828d128625046d48da52272522c5a383a107122fa45e0817f0d3e0e049979479017e03149f2827101d604740ef8051025a008aa3cc17f03de046408d805101ce51e2a47c0e70235522e1459441051a250c4a080c9264e046407380e928f152260c58380a883522c5f0828b2912523c06080c715120e2c5e0828d1b4a36a44a189410e324b741a581f124ee05bc06080c724ee07c408580732882077a7cacf952291523e544828d1ee606547f1548ba9162d1aa46c5130a4619a2a45ca89051a0e7c89c547384ca51caa44c28d2271442e82282872215521e281927928a152160f681aca9071fac3fb463f876e06743a887a88bf30384082428b94320a344a1894105162d1c6d48da522720e7c1d0838915122fa45e0817f0d3e4cbc99d85f901424f9413894830bea1c6c96086250e0618fc2b3938aa9070a341458b47143244e41cf8a8907122f040bf83a117d24cbc2fc93e501422f9406885c1004a00ec01f916f20a63be48a48fe30bb215142a3854d22da45c411f87f3095e50aea1583d0a90317940708742a7cb16a4936d16f050e414a2fcc28d168e02e47b9428b943217e41458be0970716fca2d428b8516030c06580af03ce0a34936916a85172f84146913905162e0ca268bc1071a2fa45768be5051a45ac28084df0fea2f743f4869702f250942608bcd08221182145c719051a3dcc0f380df05162f94a40871b0ba2188c14c85e104aa4f941545481851a44e45f4838d178251fe0bf947d83da069a576c71b0ba24b022fcca89051a44e41d1838b17d22f045768b8304be4cbc0e7818b030e4a4c5ee85f90bfe10b45e6841322b92bb650c8aed015e079ca2885df0ff613f45f0547b8de6501a576c28d151202dc7b9428d851a1214576547983de01fc011947782f6069aa39c2d5004551be12f932ea883060ca0c53cb84aa05d4a204aed97c207ac1468be517c21c545768b470b824f2ca374aed851a2f945f09473151207bc0648aed170603ac0468114a8db05ec0be802295db0a34a3685e70e2a0a3428192dd0fea1fec97888210c1a183c2db8aeca8e71c5428193df0fea1fec1c5839f25e220845e08b470e2a0a34a398b832812097c2f0860d28eb16dc14a54738e2a4b7414685e70c1a183c2db8aed28db0394a3654718306077a576c57906960aa41558255041608dc14c8aed02220942a37c60d0bca51b62408bcca8830e5ca2047598bbe1d623e5c7eb0f9551ae40d860ca8cf05fc99742838bce037c3fa87fb25e2177c410931505060412a32c6e90de21b3aa31c5970c3d513e386838d2819513612f8292a4db1c644a189410346069428187fb0bbe0414a2880d901c22e0c5e683ad09f21dba146d26d17c20a3438c8a1903ce140c3fd85df289e0412936ca1924da5192a25c25721ed49b6057944b051a28640f3944d170617d4a33926d280e2f04a31838d2279519e0578be127be519ca315469886e4542a33c6ad071a2f040bf825f07061aa4270544d815e0a34a26946397d2174414e544d815e28640f380df17c2512c14687190a061fec2ef810700c61fd43e492f125ba0d2c9ef838d178205fc14e8619289a1aa41c18255054a094c11a8aeca89b286406f8bdd289a4fe620993bd8bda112a9dbc6a307021de631f87028bc717b4154428d97c228640f38be5277a518c9db8b47090e17fc07b929304aa4fe405080d1004a170438a850124f61fdc3fd87790f8e208414684430c1a182c11f85450bc6081ca2f9324a7f32f945a385c10e2a079c7bc85a90bb2151c93d92dd1eee3d34031823f0696094c57653b7a8c628640f393bd17c22f94a2593b717d2121c07b944317824fe438a81e724f64b74031834b26994ede5f08be51432079c9de944b090e03dca2193b71781518e50c946328cb02e45a3428385061832a31c0af1432079c9de8be517c2512c24385ff01ee501c5e093b717d24fe40d754618b0a517e3928760a7f3137c2808bd317ba1fd43f493f8a76f16fc349838d276d510e0bf9442a77b4ef45c1545da29a10dc8b053bd97ca286406f8be10516209e08285df0ff61402145c7150bce02bc9de8b470516183440d882725e21eac98a827f27cd0a2e145828327ce4bcc98a53bd8e2a140c2f387f50ff64bc441093150c1a09549de545b81be179c3a1545984be501ca2bc1cf265d514e1d1870d076d512e5448be1143202dc0f0944b0e32140c3fd85df28a22e0c2fa9452a8ab165c9cc545383c21c6428187fb0bbe51445c193df020a0e7c1c580d9168e501c5e0545181be0412a27c0e1289b11fc5e6544b95122f8450c80b703c22f9424385010ff6177ca098105073e0e2c06c80df168e2f045c185ff280d51263858502a88f097c37386eb0706073ca0354458ff620842ef87f525e2037c2f392e5266208e4083544384be501c3798382a8831a4c1ba543fa59e0e02a1ec5a904dd50ee0f584fca8731c341db94378d7220b43d153b78e2a4edc2805435856a0aec2fc8272a86706eca06543182ea50be0ce874f0fee13f2a16c20728571da43db5429a5e21ceaa13c1d502dd509634b84130981020604080c70231508e0af8346889b039422654218d521372a0fc5f5283b165c312541b8b9e14baa0cc0c70182008aa0bc67702aa12e2a0ac1f10229504e23d93dea823056c1a2540f81be) (q (ReplayFast.packedGroup 6 0x373468c8ddb1ade37741df855b03e600ac2cf827d040a1d7c401862b1bad167638081db1c6e167474583fd08c639a421484311cb116761df862d03f20ea41d682750ab634d439088031c7620dc6c084450b3a10a46bc4d358ebe203c2c1954f1a920ff43038d34aa9f00ac17c87f29c77156c1df954e9c6f1c040ed8e3b1c960ff42318429086238daaa7c721100620dc2d0859f088a10a472e554d992e324c63a8c8f18b2317c633859f077e156c0f9827d0c5a0be4401875f0405552ea2f8582aa93003c94154618a3a0b9204bc0971aa14a6e3eb87bc9ba314e4a3087f28cdb05e434b866c99f320fc0364cc7907e081265bc7bb0e4531fe09382f72535025e6e8954707521c040ed83ab075a4a0c005800d001e009401e803f044608ac116851b0a3a163c13a809708520ff4231409787520eac1728cb7198e0f0404b8cf918fe552471dc3fd1c7531fe1fe8c7e99f30ff467c5549aa920ff469a554980960ea41d582e503e6552438f8129024e375e99c8dd6aa931ccc3af806b017253bc10282f70a72376a6e8d54707521c040ed83ab075a119c2319283001600340078025007a00fc111822b045a146c28e858f04ea10a41728cb70866331e67a8e371af231ec6978dd1077e07dc13d809500960bdc093954929dd32de6638c9b196e32b465d8c4d193e32941df81f905ee049c025809b0fe655263948766aa8f0eac1d695458aea017c115554387560eb421284272a83146ca9fc015045554f62d392e2aa7700540675539852a0352a9bc44f251154d6a158208aa67156c1ec553189864b8aa97c5511d2554b631c8662aa570ea41d59529826a191417255278b4e1752a92c54b1d25548e40b85c48007000c002825d0f120b1aa90c4830239547e1d483ad2a1554761d483ad2879546e0a4938f0cb5546631d82deaa2f0e2c5e155158a9219a2a89c6c90ccd1e4e3c994d6aa2318e4364866aaa1f153ca7f550d94fa0e34545550b814209b294dc14925361fcaa84c55b00960f7aa83c091049d541601a81492536081a992c55b2649540e2a894feaa0320643b254ff807a4a0a9dcc4ab27724dfaa7ec3ab075a53ee0298222a9f3179c306534989064d22a7bc39d261d53d63498808a81b1c5c0f3940ca9e707f40fd82b6a9e3122c20992408ef3190c3bc51c98d261ae2800d00123920c3c8384a8980464e0c54454ef806a0802a76c0b703c20672a75c5a90ba94ef607293bca9d31ba437c861ea80b07a407094050a05539e03694e5907e081aa71c18b0d5213629e1c70b2785538607380e90045537e03f807300454fa69f483b886e705d43498372a9bb19ec1a454db882611a491e54d983d211c42fc54d78cee055419754d584764162a69c54507a153469da86ba97830e5c5e054cfa0b608f48c054cd9de244b411f9048a9971fe43fd883510421a2c3708608a98b057c01182cb0689047ea62811f16d953262048252a5df4bbc9d454c78ce60cbaa62c11f0b8630ea922c671106220e43fe87e50a0606d425b4fb3a65607f426e80a9030a09cc2928022906319c434341339f6620c49068441248904be099812f03bd4cb62e085bf16ed06b60d6932d02fa09ca60ec00b002a0352516cc1d147a11a45164c1d88ee11b460e54c3875205fc0ef4c1582fe0e0a398c6e70d461a9c398852e946730542388a32a92b09c42fb9494983f307c61c54c18bfe03dc23154bf84f6344aa5ed04b1ed609ec87b53e787de0fb4126432d82aa0cb23ccc25707121a5c0bc93e706ea1e643d154bb814252e62d48270a96f07ac9f34c1f88d2307aa59d4b3147a11d452054b582fe4ceaa59c47708f230e2a58c34d143d52be31d8668a95b079c98a871725e21e841dc4b8383c21c2405b8b82a8d72024a3552eb83c21d043a892eaa95749e408254a982fe51baa40c71503d25202a53c0f3043a0aeaa52c7d7093128663738a188eb31d6408254a38a9a1992a50c04904252fa62ff8be8a93f0ad40ea8348a93b0fc4232549783ca11d4a2454798d221ae2a1fd4450ce9501622593e58f9a1fea9e1d3a9276a1ada7a2d383057536461e583c909ad2fa607b82ba97cb05fc0d5432d8cee0cb25f0c461265625025eec18503bd2f6637386eb09b62f4e0e7928e8ea71d4c0ce4bcd84164cc25e0c1750d2650140ce4b478ea61ada544c26125251e7e3cb872b06e6053c15f83448f371e7c3cd4a19831650fc7a2494384be250607b93c28eef1ca43bb47b18e4a1ec225ec063096b082c2bc825085170a2c2338a89096a2f944a1894128f207bc25e8bcd01da17cc23183e5035e02fc06280230edf05ec0d544bda92e0a2a25aca890516119c9f28a1917ca1dbc5a38be909be2f845ee8bd308d207ac38c8bcd01da17cc947846308220f5c5ec848b27521fe43fa87e30fd212d436d84bc968f07bc1d0838d168e2f0406493928edf4f9450c8a890516119c4a189410ede03b4a4e476f9b1a36440f7811b017e03140d1876ea93b2f34a4bc46917c12f96145949717c9526e01f83d4a76f0ea49db5499a76a4ea2544ca8917c1524e0e7811c9513524ca4c8be50e362a24145846708d22f342f99359073e522c5a354998516525e23a8be0a927524c5f454958b664a3aa49ca8907464d645f054918ba2034aa45c5d10c4551e650c93e5a7ca2f82a20c3e508bd4f9623b828a851b) (ReplayFast.packedGroup 6 0x8b411f8223044a53f464f8d2f002a146c63382750c5a317c635875f0e42200c2d0883698d70ea41d6827518be1ffc63544179aa2025c68985b50eba322420b88150ed2081c101803904ee54746ba82791be532261d583ad045a08fc11294fd192e144428e86630d92322220bc4170fc9347e2a686630a4617523f2c0971b25105e6a880971a2616d43ae95470072081c3b387b507a2105c7278cef0a9a12ac71f8e450c72339220bcd51012e344c01c85b50eba081c3b387b507a21d7c39083bd03e60eac1d6855b191e160c3018cd90956347c1a58c93082e010c025822b192e3224288851b0d92175220bc70f07ba0f7c2f2846b0ce220c441c87e50f9e12dc0de81530896105c3944d1f8c06354404b866b0b6a0eac1d68d1f0a22146c2ea831b06261b24a958e7097e70d3c5f94d298b4e3e8268fc2250456014c1294d118a9a3396364866298df063c2754c538986127a335cd130b6a1d74aa3866b18a6384472795471b3237346348cee98a731bc6298db698d312bc7ea4c5398d2324c6294c8f807234a41034c5380720eac1b1822d040e1d9c39b87b507a24af464b84af18a531a601c828b191e31a4667c04b19c931a664b868118d1323e04894fc98df38a47198ccf18de324c6f186f78d020a2a335cd930b6a1d746b783ab1a2219ac37b822d047a53f41b18c688cd715341d583ad191e014c115851d0cd61b247404d119a22544c7404d19806a08eca734d11809600e4672c23f29cd31ee1a8828a8def34bc01c83bd0a9a07cc37b81d107560eb4103875f0e42199c33486c90a3a18a429186390456200c26c8043002a014c1ee842b082a31ea667c23f0056012ca734c4d8a4619923aec75d05ce366468c8ccf05e6347a3aec2e7189a1d7417882f719c9324e12194fc8ebb36646ef86670d9237622dac75d0b6a344c626c2e71b320be46c345b59b261d746888d6f1b6e16d46a48039189a324ca7e8243045a37c410386811a531d843929324989b00e42ad862d03f20ef4025823f1cd2375c390880307a20f742548445082a3a1473c8e5d0986550a2dacdb71a2618b41d483ab075a3134116823f04460894a7e85b5002a146c2cf827518bd34463ae8d111a8e376c01c952b193e39d41168d4c9a230ef4aa38d111a52373472581f3007254ac64f8e3f045a18ac25482070ebe1d9c3b287b51032213432e8d2f0b76200a688cd872a56327c1168d111a9239e401c8d4d895234eea1582069a23327c116952b0ab60ef41d483ab075a313469d862b09523534115851b0a3a0b9400e8275199e344401b81f70b3e4eb41e84d4d877a0ea41d583ad0086005400b805305ca3164291884d04ea1ebc68881f71c75327e1d483ab075a088c112801728c1313601c81f30ab60ef410392a30ece1d843da872507a24c942c1864d0b72200a3aed54707520eac1d68c4d193e38241738d870eba005c02982e50a3a18ec1128e331c9e325c6a6822d005a35cc103475d9c12361c6c983ab075a088c116952b05ce551c70c875d1a5238fc7058cee9c33352473c8d091c1700e43f984ab28551d761d483ab075a08ac28e82e5003a155428d8223045a0b9c68983bd03e600e43f9875f0ece1d846b987210f6a1c9421a83d10b06367c2dc84290eba200c222848d07b138266c38d9987520eac1d68d7185be0b7428e8d41802e08aa682c2750529327e1d483ab1c52351c7478e8b1bb600e4a95863b05be39d41738d051c1212ac1439534989b31346db4c83814209d2626cc9f1a26364c6de84351b3e3964626859f1ad531d6aa58208989b10d46cf85b50c5218cc3aec3ab075a1d74641844119123864626475d87560eb4029822b0a3636ac2208db12a6232a22dac43500720ef469781f9075220143ae87bb0ed220dc11687f3040a0bac13b827d0b6a4cac6b8824318bd20deaa383ab075a088c11294fd0086005428d8c7518f610a422288369a5f551c1d583ad0aaa156c115805318e916d637b83a90e020eac1d682771a5e146c2da822b002a09b2697c3a9075a09dc13e826f1ad5327e0fc954707520eac1d68d41045a08fc11182251a4634a46a48043002a146c28e8555077a09d4688859f086a34bc2148445106e1eec64f88049a8335046b7d5471b3135066b78d231a9210d4697855b077e07e472c8d110b3e382c3ad8629193f18cc69d83ab075a11046a08c9f1c33130c05184a50856005c28d822a9c1700b42cec04b0b3935ce0168e7c9adf156c02595470e02076c0158d731c5a382c6b7875f0ece1d846ba87210e6e1c9472c883700d6160c23280fb0c0611cc2438e189c171fcc1788df29baf00ac02587b70e7201b26b9c02b1bae382c73e87f3040a0bc413e8d729cfb012c67c4e0b8056012c67c87f305e2382a734c02b00961ccc0364dd78ab60efc0fc83a907560eb46eb8e591cba10dc664951f014209dc13a82050b36146c291875f0456200c00b8633267239e272cc3a9075a38de2d980ad04e9375e22084351bae02840568cba9baf0ea41d682750b66367a6b7c04b04fa34d667c82048b3b1cdc03640979aa2551c1d483ab075a025c28885310a2614542a585510a9e0894115822d0086005400b805304ea0b94aa6859d1c9e3a3c6ef8d4d1d2236141df855b03f200ac2cf827d040a1d7c4018633267239f22cec3a907560b941d682750b3a)))) (q (q (ReplayFast.packedGroup 6 0x138a719c3cb094d38b618782069c5313dc27c8e238b4e109235dc70b0d7518fe23c80b703c21c241d194330c7d382e354818b0705378ea2e8f749bbf07ec1254ddd88fe118a6ecc4ef0ca213fc6e9d3650d0d371638d92b49b330d7c1a34d85825e4ce26bfc56b1961339667282f905f63aa2672cead061e3b02417c2851afd1db63b6803d1d551db601e8025001a1db4672882f1b0a3b2c1fe84331d993616256862b0252169c21584bb09321f6439f8ec5061a06549524d798d3a1352417c4ad0c560f4c01e802503e60c3c2a18d791b0a4a943a387490eca20bc411865d04ee09ec35685dd0b523baa6c2cd79007e00f49af4d7983e600f40128d789b0316a42ec4d799af2208c1428ef29af3150c18784ad0c5604a46bc4d7f8612065494e82089af7169c214476d807a0094672876d1daa10fc1fe8ecc8edb1db47804d798ebe1d9c3b287d30e92206424c92a5257219726bac2711ae7146c1134cf58b6610aa3b6c30f095a04a43b64ce5807a3c0a66fc16b02ca077a66bc4e1030213aa664c4e109d6330e0c084dc997f1ab495d4cbb8ab6012c1ee4cb1866208a2656c55d294132962ad858499370cc41704c678fb21cfc0a4476d8eda4ab2623c6f10dd2310633086ca987f00e41044c03806200ac74e41f582560bc416381f504112dee01a8367024e09743ba87710f161d7c1638507041118c600e80d48c5f102c12442598e260ed470c8686841f007406841f58f0e1d7a0c8c1e30c7d026604c8d8c81c71b24a5140999a2633940e481d101c632c46568c9b034e00e42a282f1024e0644104875f0ece1d943b187870e92205c0fa8319041e0b1c31480991992344466140998f0e1dc46208099086a32ea107c12706ce32ec1c5814b095632fc66186391a2210d466441f5824e378c12c82c307160ef404b81f507520eb45bd820f0e3e024c17542c3824e050a12cc3a903272ce41c58a5a832309dc13c8287194a547466440e39a2633940718d9281331e740938cdf024e025c1b3859f04b2097416383a70586171415182a1013218bc318871703260c9c9ba40e398ce0c4c18c8d870c92038c0c88cd88a1b169c2ee41918072151417381910eca1e743b387370e921d7c3c38771012e0ea409384ab180609e41b382c3100e0b1c286862904b2097410682a10132335c61f8c4719bf0b9c1d18142988f0d845824c3f812e0834107834b05ce1ab41d3843b032601b47058c3f0816311a66bccdf19ae198a66fc5130a9a3a1472e95311cf1335e1a582e70d5a0e9c0c98e0b18921b246254c039806396466b8d731b79335e21a8d9e980712ac6bd8d7f0c72300c33186c91b0210d46298d789807144c2a695311b0210d46bc4191841209dc13c819081c70b9c2a2803919b2335c071820904ee0646a8f8d6a81c7049c17383bd0ebe1d9c3a4814b03220e2c04b81f507520eac1d68beb17220c9c107871f01c6300c38992a117fd335e093834b05ce151401c809707520eac13c836704122fac3b383290e92052c0c98e111805319e1d48c6719ea337c1788bb906ce335a67ac54500720ea41848bb9071254d2633c5450072025c1d58d8519be0c2425584af1b32371467a827906c608240b6822d0ece319c39b8d749b33337c2578ddf1bb20c242a28039012e08bc10387670e6e199c3648ddd0876374c2058d7518cd36167118cd7095612bc67a4d098ece1d240a14cf59b0a342421a8cf49b0b35cc6c28d7b1afe1534a884cf59d2239e46c0863919ea3662684cd091cb23664a468e609a1336146bd8d7f1af218e4a988cf58a2619a266bccd71cb235cc67a84351a11388e1788545007209e410487670e9233641b383a907562ebc04b8329063e049c25781430516064c7084e198f5620ea708c7130d0e20ec3d583b89c17025c193820d03821ea41b083a91606382638983b89be70e8c5ac4df18a26148c3314de387520eac5d7838b14f534ee0f3944e99cb344c69d85310a8a150c29f8e331c5a18ec6728e229bb700540684dd7801e00740674dc7809208c4a734d3b99b2371c6c9952b1a7612ac6d54d3b812e00e411783031a75371e6c98cd91b8e32a26e6c3a9075637326e3cdd7061e371a6ebc3a9075637046c48dcd8c760c4416f4dc7807254ac6e682091b8e36aa6e6c2772a3e35ac13c8d8c9b8f12b4094876c9b330ea41d68c829aeb01240364d7387520eb42d48c829adf156c025858300d611cc1ee4d518ab6353630385829a9301ac999858280070d9c0014cbb994a396465d4d478ab6160a62cc83f29dd105e31c933885d70ea41d68c5e812f35441d583ad012e105c3e18247106e364c1758039005a3162175c2eb1a2531ae30c92de85d731ac17382fd05d636646e34c6b8a8a0eac1d6856b0456010c3e1822d048e31aa697c52304e9348e0eb81c902dd33be97e83d0992f00e4a158204992700b41e892fd00d5322601c8d3a98d7081c3b3873700da318262fc29d052616a413a483787560eb43e182451b111f963df875a8b3b1674409475d8a361772335c3a907560eb4137954104d9105e04b84170cd614e429b8d228cd738a42a28d46882f105c6db45b58a36175220bcd51012e344c2da875d082e1f941de8039106e081c3b387370f6a19ac42684af257a3544aa38cee8cd719ac3248c6119260c6a41bc039077a07cc1d483ab075a) (ReplayFast.packedGroup 6 0x39b40948539293632f44178dfe808b04f424b81dd03963a4c08b8045088e39a46d14045808a13e465d8c1114461c8407f847b101e328c29c8582885b540c74e8c8c83b32c1c588846f1625051666e8009027a05140ec952f1a4d0766004823f03b254bc63941d9aa06365a0a2c1d90a7208fc01a8e3f028a540c7108df7196a04a44174145990e04a40a241d98396074c0d381dd1a4e34846519503032a316c1fe81171cea34e20a2cc6d105e3142049c303040d00260048e3f1b5d00260498cdd0252337401b8537027a0f443db87390e7e002420e81488013125c0048331062205141b1822d03b1107620e8d1b0612372220ec2f705e63482049c0931b1608f468b441b982630942388a30812714dc0498cdd006e0f443db87691a2e081c20cc3031b15076695e8c64812704f466e400999ba125c09e841b0012356c29b841907a21edc39c935b1a1e0c0c6ab816d18ba4c2c95e400983b2358c20d813d092e024ca8183fd18ba35840148e691abe00242998d671aca526c71d400980960efc02284f709f2111c4bd8c0d181e32ec24887c10f76002420e8804812707646b1813d092e0efc02284f91ad214d431583fd1ac239a46af844712f6101462e80931976166c3f240938052125c02581d91ac618ac29a841b027a0efc02284f709f225ec65d8c0f0f821eec0048805012610742168d5e83b304f424b81d90df613dc27c83cb0912129c1a484b11ab60ff42028d61268a12849a78523003a0d2c2168d5f088e30345f7867702aa1e4c25b44b189ee0f2c2538d55083604f429b8e3f1ad20bec9ad441b89ee04a40938d631c66355220cc0391a1d0f7e0f98823261a21020a2c243028904f609e83df0832106c1848df71c7e12ac701441b88320f7c01a8539027a125c20d84b1199e31ca258ce3f006a14e42558ccf190d106e20c8e3f07be00d429c804509f2106c255816d1bda08f410387610e4a160c20580911cca123623a846b1611106e20c83df006a14e409e804503b21bec6ad8e2702da379c11e82070ec21c94246840b068a160c70e863b0c0e106a246c053008a102c04885831c3a08a4303851d083734447184419827a365c1ef80350a7207cc09e8497077e011427b84f9095e38d46b483cb094e12849a28de10242007400b851d0c52148c17b842d1cc61064162831d0452106c0488c98883714e40f983bf00963f543af87210e3e200c20d8cba88331e2c287831908310f7e09e83df1a4e12bc6a743df87be38fc69f43df827a12ac693413d827a14549a2855119aa153c37a413da9fe125c27b87551d2604f4aa484a0827b04f464384ad1d3a326209ec02f1cd20f340ee81cb027a328c6998d3f07fa045c5128d38827b012c1df804503e614e411f92bd266e1ccc39c87350e4220543b08cbb07be160c7ea86710e1e0c3c1848303027a1a1c38f88390fba12c42468803083637f23aac3fd008a35146468e670a7208fc3aa87330e721c8440a8cbb08d6160a66ace89095a39ca63cccbb0f7f1efc3b34755991a15f601492bc892f13e46ce93531aa50516198836280ab552c10340458aaa15742ad804518f2015466e855d0ab6011463c857d0aaa357469682f7060605149d78de8808b15f42ad855d008a3944696830b1ab237e20a2c4f9271d01162ad855d19aa373c70a802d0ab2141428584ed1c7e390c255812907a21ebc3db87d30e7e1ce424b8499028a05dc022823f1a590116038806d03c2011c02287550971373e66e83eb0afa0b9c2ad855d26be39442a886690c76373c1798df8a6bf15f42ad830d1bf115f62ad857d1c2a0fac6ce4fd5847e081a2bec55b0aba33742be84af0956394471f8e428afb33742ad855d0a0a13e42be93531faa35547308e4302524d6a2beccdd006e14149af855b0aba4e4472883d10f6e1da47ea8dcf06220a2c2be82071a594e4666e80371a5a1414285939107a215f4a1653dbaa02081a9d7c24300a632c29c7cdcf26a63552721c4f91ac64d4c721535fa69e4d7c66a84051c2a39842ad83f91c864e3c094850526b54eb611e8206a71f156c2ae84ab095a3854a818e50a6bf076437d83450ab615742aa934f07f23574048934698f313e463c935318b9356627c93531ab137a627c8de926a6355a992c02b19f14c2e119823f18b94aee29185150bb934b627c8d2ca57302841384bc78e721f0220cc4f709f2106420a8bc6a4f707a493d52b5a5ee368a958c3310445214e024885284231574024823904214ab629c92b0a54316a41394d2d8aba156c68793531a5933ce0f58719275e0ee266ac4f90aba156c66a935319e5289622380ff1449385627c855d0ab6356c9a98e149ca313e46b493531ca13b069e4860c987f151461f4ead89ee13e497b4e9daa5e38ea748c19515013a3e026856307b939763158e5d2549289e01f83d50de9289627b84f9144a122c5134e8ba6ca1a2a3aac7e30ea9015602a930a8deb1bd437684f70d961382742c12929493a0628a95488e4f1c9c3d9475d8a221d7271dc1cb03a613dc71d4e798c760b8a73ac0ff1395033600a80cc9ce304a49ce81449cd313dc27c8427084a003428992829cc313dc7194e5da71e19722f1c0e50bc5392e72585029c8b1c5c2f281e708e639141dc4e4f8e2a11ec2808e4ba792183a722d3db0f4d331e66380709c7f18e49a24e3b834e)) (q (ReplayFast.packedGroup 6 0x297a6fec37f1bfa0e02acec18704e1566e0ea811cab3311a459d55978a4a1802acac5a30bad564e2b6840eab2305fc1648380ab1f07ec0ff8342ab1b16b495c558b8fd620322b2c5650b3156260478252a58700ac9618d60ab0f168c2ec47e58bf61f92ac2c2d10701560e53483a316e9560638386510d0d55fe009802101a93d2e32b8141016e3d2aabec21700c155ee37986eb0d9555e60ff83cb0c8a14baabbc409049923e647c88fb0a5d23ce47888f30a5d55d61669410a7df0fc49f75573855e0d22346c1fd03f639d2344c68d0daa1a22ab8c35f045555be38584faaadb0d84129556b871a1a4cab4c6510d6d559e07c81deaa971c4432b954aaacb14442c893fb090a02342a79563a72a103c07483e8aac31214aafc08d0231557632b8653162d1bb60f284fd0fee02f43a786ecaab702941385559a67213723e5cd690f96362aaabc65905155556329865115c9554e005801503de0352a4cd499239155461ce92a2aa9f1d84101554d8746299aaa5cdd309f54fee24285910c414e869fd93a0aa93137c9f955478e22140aaa1c01701f155062058252aa6b4fec9d5840ea0d30234a294fbf82aa12da5f7cbef1f7e41a485e4bc78096542451dcbc700d506860d08a3aa0d30bec1879068aa471c2c9d4530d83064c341c0551187464a8a7f9c3511fe5540610a835b049553f6164933aa9cf4ceca72c1cd06911c8e39a8722a9ab136c26a8185267153461cc929ca9771c5428154a58e2a13ea7dfcbef1f9130366068fbea9434d4c207549787364a72033d4e500cd37462ad8dd0a4eb012c93a8d46a9031c0437f86f9069251861bb81dea8a703b42409394998f00ac66352b78262077a8d7d2b70f453e0e8d78f891efe10d47c1544f87364a8aa19c18b03061292a16c02b1ac2012c96154258072081aa09c6f30dd61b3aa07d5230ec53c1e93c810099cb11bc56241b382ee1d4ca3c41a199ca3aec17b8f06833f067c0d981a0a80b00d41024c418de61bac62053f9a6a64bec15a4bf198560d445f853dd86a22bda9d7c9e713be4eb623789e4a13b2c2c2348b20a0cb016c1144fbfa13a3efc17d9064a16f028c0684fd59faa42da9d5c05f044d4d3e02d934e9daf00fc06a476b8aba08443b585829477339476b4a2b945611a451d53918ce63762609d017182640c29c7c7070ca61a1a066c00b01994d7e1aa834d169d4d3e19b8228a69310e4225534580523b1a986c12d03bd4c2e2df8b48a60f075493b80a105694b762ae8582a53b07ac94e4ff79fee4ab60ea8114a5474dfc96d8d58a53b1c649ee8d58a4eb4ccc03552678bfe121a8cec69727554666240811c96cb2cf45b3865316c9422610a8346a0570244129501f842a357a228c45125113fde28985110e02397408a897b01d618027f9c6730d153f56847843521413d560c584dc9d3b05fc1c04e898b7e2b2a73ac0eb056939ce15786009c87390c5acc39d070e2d62736cacb071a2aea734c0eb03de0472733ce67211210e47a84e67888210d47aa4e63814203425bbc6590cae2dda72ec1c3039e0452728c383182a061c06a4e4396920e3459c4e35822238c601d80d09c4f07bc0d34e21958e170c5944e1d88a23e8270acacb074629126ffc8330d0d37f605482709bf3145428883311962005c1724ded82f604da6f4c3bd254507d631981f49bcf14dc9ad4d859c7e36125bdc2f316f52a26a798a888e631bcc3984d4d8a6635326ecc7071bb131fe01a8c7e9bbb11c4a024c8f8a6e323a68cc3031a31373e2399480970711e45c14dc583ce503a646c565191928c60988a308fbb07a43ee4daf8a723f52049c0350125367629b939e9b330ea46e24d8b81ca4fe26b4c1792849359e0f394509acb07a4a0944ff89de13fa6b1c39f27d9358601592ac944f54bc5134cad847232b26afc15b1b3135762f98ddc980700e46014d5b89024c1a1b9c39706e521360f1945290830ef4426482383ee21020f9c1f31045356638c92669aaf0a44a5d4d5581da4d226a9c4f724e935460e181cf023535166a28977071622da6a2c38d0746227a216c4ad085934e6261842a9a6750d41364d2d8a6e00e49d64d0f8aca159c3814cd58c760c443344ccf84be382a65ec0a1013a4a4a65ac7150b7e5344a4b4ca3803a003c08981a5019d32660c084d8991b168c2a3852e80b301640ef4c87a99a317612094d498a307bc07481de982712bc8154c0f824e0112606cc0d05f20bdc80f4c0d9fe60c3c8cc4bef97de46741878ff697df0be417b903097bb025c1188c6095074d0c93582289463074c0e88a258ef20b8a4bdc4f901da077a427c1fb078e15d490b4839a3b610d48f5482f870e0e2c5424827870e0e2c54148138b6602b426f842a8fcb17dc29747dd81be11ec41347938e324b723c5c63b0cc5132e05584cb08551d5605082728e3f07c442794df0df713dc5ee46f58d3e0b241c081cd06811bb60bb84b0833707940cd44b183ca0672253c7111061124674084a0885b00d41878e5c83bb0c3c17d8d1a83970a44068414586220b8209ec12705ee4d6a08bc63b0cc9011601a929d040d00260048d97028a125c37f86ed09f215e4216804b19ba04f401483fd008a16dc299861d022e354430388131826309439b847100d5045e1fe8da8808b33741fe842d005204f42a89503028a38fc0228e651a72) (q (ReplayFast.packedGroup 6 0x4c262b78226a60f46ccabd51cfa30a12bc7f551b9881e15b4a29938ca3673aecac34edd84663b7279ec7012926566c08e897b01d657e42d195a50c0257fc64695929e3b17fc78e4f23a612150c2a291529e3b15bc9fc4ebba60e31062e98c409d673acc25784ab239d3ace8dc84ad23653abe78e8eaf1d6612a475d4f1d9e3a12bc2558f3c9e3b3c8c2568f1ca16712ac85955db846259d2983cc410cc2146428b87010de61bfc37595db01d65a640899685018a1b34b4481a3055e4c1c0ef5697a7623bfcb4b8ebea7635a749d89032ad3b08fc11890d4ad0b5a14aed569b9dfe08f475f5685983a144c2ff8fa12cc6198428a85110de61bacb4182291cea1d54366968506ee0c62b4cc0eb27295a568bc84ad095e452aaedc5470a9e576c0768481023a524c20781ef08ae5a52318c00f0c615a5e11f82331db55a5637986610a2a1bac3669685ad0a556427156938c56197281bd0371e323b141198edea06f5a4c8408239206d5a4e118823f21c542368468fbd095a4252b38d12f218e3bc482482312ce15a468b7827d21f95a3e0c5933aad1b2c041c58a52ad17440489f827920b15a2637986eb0cc21b3428c85170a2a1c0437f9467018a02fc0d1831903be04b40af82e4ad0f14e442956858d92138c26e813506315a0e1ae815b26e143368bd8efd219a5a0c98092c320995a0e016853700d21ce439a87b70ec20f446b0936cad0310bc828567d8cc259f2b3fc6f30dd61b2c620967d8cbe4daab29c38b2ca54f769ee8b26acf729441c58afe9c971c547255679a6b22c82b3bc5f725c657dab3ac04900cd59c60249670ace714e403355cd855e5732b38c53f00cf00ac033560f83fe583a866c04b00924332b37c3110d9559b601a8eaeacd714fc1035669805601c2b33c53d260543a6025804921d1251e4ba896d128e0d443c9566381160d840f8966308125996acd816eacc7022cab6565ba4d2596ab30c6610aa5597e218843b228d597687c827d209949a6934910304f2416ab2dd0f7228209f482556578de61bac3658c412cad596689c9137085e44cab2bc65f0fc95956acb84812bf1594e0ba8190aca31bcc3758e0b09c61b3ab24c7152c911a2638986890771593e38086ff2c9b04bc250563d8a7e214a54bd63d14d20e2454b564b8022007c06a564988ea170436b56478e2e0ee2aebc6712bad5916339832aac871c5c30652e7a9364e327f2d2e71fc94f26a5293c90c15590638a86d6ac7758ec54a838914cd58fe9e793eaac7b0e7c1c58b54ac770e7c1c58b5286eb1b6c1ba559da6de567499d51eba3d610bc8ed563984be0b449b75637815e0a4a95bd2b705c958d61728318ac67097c14a56318046585432f962f85a60c62b16c6f30dd61b2c620865f2641302e1c38c0aac57097c60a55f5830a57d260fc475183d58a6aed9616ab5f021412951af873a46bcad7538fa71e53dab00c2e10a5249daadfc7010dfe16b413a9601014a077a9e9c1e927a54f0e32893c2a7cb362c9f295bea7a702dc9e946899c321a229c7ce19271d589e05b8bc0ac4b07f4149404d809a084ab11c5152c2d4f2e3cb93caac4316fc8e451ab8cbe0c628d0d19f235610d48d0479189c206aa3c0c7810f21587e01d80ceac3b028414a4c1b88da306ab0dce19106158661849026ac2f168c2ea554783d2551a8c3c09104993fee7fd918705ee41b2b0ac5a32c27174c2975611905a1acab07d2b7004557ae048956ca7371c0437f95eb273608aa783cf070a05583637995e50ba231049b555b38e2256ca5bcc35506a22de2b05c34d171952c6a58835506a22842a58d4b105155756aea8b84ac1358241ce83a3139158264e9839b14354a1e38086f30dfe1bac37c82950d9607f432f87e50b5a4a1a0cfc751033d581e008801f019d58161f28060aa77002ca9d56038d92347aaf4c54d0ba94ade38086ff025a4ada9bbc7010dfe57a49bb9601815257a2affc5210a4e18021dac713076957e61e395f8a61b1c0437986ff052a4c34af455fd8ada0fa2afdc63b05c157e61e495972bef03b422f50ed9e6642a442990ecabeb13ac26d55f381d20182af8c6f3070257a2af7c02b258957b629f8d18abd7016cae455e98b5a09d2af3c1ef01920452956c1c52559576e28895daabcb197c87355e383fe14bc16c9418abc30e1c1cd839d1535566e0e2959aabbf07f414b55dd8a7e331aaedc5130c0157665f383a3150d575e3398bf4951b0e6c1c38a8c970b29bc1d18b84977f575c543838b177d575e1cd8387152d565e28f9596abab0e6c1ce8a78ab931c0437986ff0dd65722ae9c5ab0851574604f809d03bd573e23b846913bd57362d68270ab9702a40ef55c9a68608aaae3c1ed06c24d340d5808500f205ec0be802303fe0c4aae2c4852805524e0e19492868b0b2499d81cd0689570e2d58fa0ab83073c1c255bf88d213f2adec14f06914676277919d26c54666076808f233156ee2d6826eab730d2c1a14e9d85a23a72adbc34b049156d632f86ccab67551c3388e8aa93f07f40fd81ff293d56c60ff8348ab5f078c1cd83b4aaeb0d74aba55ad8b2e094aad5c1e908e2140aa27c355289d56a60f183a3261e3864ac055a7881a0462ad2c51d0a461802ac5c4f51ad21a5cac555a39676104c5a055a18de61bac366559f88d2362aa44c2d12911064e0c9839b070e) (ReplayFast.packedGroup 6 0x40caaf2c5710e051966aae8658ab7753cc011938300a60aea609d031243a304a32cc28b162a196459542bd83f60af2acbc1e7207d55f603c957cab27079c1db55758bce18343be82aaa61b17b49de930d0555558e9f48104aa93056c0b75535806a3424103548983ce1a225a8d489167a0e1c5a8548987320e245dc5031a06248a2a29d14d22fe12bc7f3542b8c760b929e7c5110a36175a7c4d12d1f1241220abc1ff02ae056cb0053cda2ea453c2558fe8a76345348b984ab1fcd10962d78424a75716942eb53818de61b9c30f53778b16164490b53618de61b9c311535b8bc64ef4986c7cf0f0516362c68593242d00260048dba829b151425581292a09051e0a68005028d4c1e2a3851b0b314ade1c68a4ca50f12bc77f52719eee09ec880442d8a8610b23ccc1eb0f3139ce2d68e72a4bf1514b42520f8b6e599a8f6c6992bc9471e3549488889b17b42264daf805636ba8dcc6792ae93a763518e9ca3631a74aa450d58aea4eaa70ec5ab1c393e6e86a822f20b13e4e364831a9f1308cc8634f379e6e3e167cd843b087e10c47c94f7f9f123e1421d843f1efd3e167c2844123613e268e391b7087a3e228d9d127224210f47b451798222188212dd1ed04b649c413d8f78a1e7268c4d5848b13293e962d584249f373e6c219843d241d3e6e7cd842f1f4900660468018a1e358e499050dba0a63bfc8a450cd8a8e1762859c57f184d4276029930899cb33945634b9197220e2c5385031a4be12ac8184fc59f8a42cc7e54fc5895212bc7e24fe5ad2a3f948bc448d88ea3b0206bc48d2139006606b801920eb121408c4af386a22bca81ec34f06ae2fda760c7151d82529279ec0eb02293b8e7718f3d047e08c487850098ade08927fecaf10716292a77bd03d2c8d035e06b80190526046477b9625255a3fdcb2a81f1022a4ddc16794e107fa01027fbc0eb28293bde00c92ad1cba4cec0f8811501d64dda739c56f1ce52a6654c8ef09ddb14e402580669db33bb411b8ed89d2f3a9411b8e969ccf2b241a88ab881af006495680d726e5096e8f6827d24e1035e7fe83fd081212041a580191dee096c7fb80d71d32110477a40d7a76215bc06b8e67047e453c21a91629fef0d2c804425b8032598c12d82af2d2e3fda12dc29f00320b9c804825b1e9a1104826425ba0ea3a6412d8ee8a0eb08fc7bb825b2201402600c96631fef40242e0884b2cf13bde7fe84091fee1bcc3758ef7219a41d42d695bb2cde5672866cff7217b41048c050759fee0d2c00c96631ef2402482d827b22054106780823f20b53bde0758019282933966728abc9dcf3b9c87990bb04623d0a773cef71daa08cc7734ef7847e3bda81fd03d27d52bd657a8351164540f69e79642a06b4e246bd500999e62b12771cee31da208cc79f4ff7ab0e00640f88ff69ffb006408c4f558a9e561a79ed0b5047240f2797c1fd05293c7693b93709e2300acb34883f04013bfe61f8545007250aa37fc5412179006637980190bea121437f85d121ce524cacd80c126e60c44af882949def410411c90ba9db701247e74ebb9ffa402425490028dff0064242959b0dfe4dc2663c23b1db51bfe00c86ff27f617d4ac685f10bde0d2cabd865f2cb633cc479477781364f3237fc0192936121430985f30be2558a296c12909564d6a00cc777003214b4b318ebb0dfe159432f80c9198e5954b19969726c207ac4674cc7852a16b40fe86eb0de61b3c06392830192030499096570a5e09d4ae9856d081e0434089930d09c64ce47aa4777803214b4b318ebb0ade0a541579381250d14b6b318ebb0dfe159400c80c72506197c13b80fb0e021b242968777021a044c1f88d8521991dde0f88f3c8a5b598c32f81fb0ade5854b41852c8dff006437f86f30dd61b2ca4d831b0de61bac36582911cea1b3406481f106ba41a479e84e32b4a0c640868e0b256d1bfe37986eb0d96526c00c86f30dd61b2c791856f0522168c36680c904ee3aecb3185651e3a120430086ff0eee14b2411c31b06620c623bbc0fb09c6382c1ae8cc70eee412c82e904910464162663cf031de63bfc77888238d022d5a3bbccc70476533237fc29f0de61bac36585a31c3a044c2b781fb05221b3406480c1018e0b9c07d86ff0df25854b1896390086005c02d82b3031a131c79182771dee3afc826905120863ee482a83bd005a026c41181f702521dda77bcee51e063ba477b83df1d553b960158069107e0822761d52f0d953af67978edd1da63af411b8ec29dbb3b7411e822f1dc93b7676e8f109e5f2a641208235047640fa78ec56f081e3c74a9a4a9991aa40d411c907491ab08fc11890da80333aec74991b31d76598c38086ff260e1594a299593153207bc06280bf03460064240810d03be2354acb95ff24ed2356b3182e701f61bcc34694352c5a5644a5a83112ce223049d88edb045e3afa460c8d506a2230200cc0bf018a598c75d85650cbe1c0437f840f078e3cbc00c91b89e5f1f94afe927718a12a6675d96632366514cac985652afe592cb16958d2cb65944797903727622a6454b857f1dfd3cbe5228ac51fa62aea793cf27085e10ec79756858a7a14dc85d56758a7214fc2a29226ab27598c38086ff0ade564c0f781a32cea04340ef934f20ca0cf41895675823a57e607593a0ab2707ecabf8c1d2c5a4c22a29d1b32825))))) (q (q (q (ReplayFast.packedGroup 6 0x119c6228c4b1a1e15c430e8463186203b46574c9d83f2342c21f843b193a33aea978cea97a713c427784f3185e1a744cf89a109da2f4c2108e1f1556381c72d94e31c91396e70384f109de13cc617869d0946133c1c08e498716301a70fc69d0d9e15340c08d530c7214bc3f281ab038e0724af2846297a7535431c8bd29c03062c6e5c6a90701356e27984ef08f2356c51b4dbf9cf612ac7174b47968e53b26bec54d0a9218720e2c1c5034d340e4f284791641312e2768d03188b311421d8c4a9a5739ec71784ab1a15341e2768d038e061324673d6ab1c4933462a486628fa30f242a687d0999707e42a685511996397c2178e2e999710c421d8e16998b06140114cb3839e116426e4ca183de4c121ecd5ff0a5d07e627884f309de30bc1ec81f91b86119c60b8cb31942117422f86f3039e1372659cc1707b2119c662845d07b2305c66285f309e613bc6598c30998b07e41fb83eb1c56396c7414cb389e613bc23395f7195f11e451b4ca78d3a13725e9c4d509ae1bcc5e94c7783165082610c1cf08bd1a9635086a50a5d2f1e2f9928e8faf16fc74343d987b207e46e184f309de308468187d708063a0a3ebc4af1c491ef6076846287b30f6460b476389e613bc61043d988ce370c0fc85c509861d8c20684031942104427a84f3084253041ec8e1f190a3904016804b07b61f043b4843b087a39ec6608d572d4e35f43ff8d3c87b3119c6e181f90b8a130c6508763081a100c5e383d90f7a1f5cb4f84a91b292f1e7098bc718ed0f6627a84f307b20f6c282800100964eec6384763994213d42798e491cee1d8c2028e2b0a8212a49dd969f0002329a3b1ce771942392427a84f3081e32443b1804b2d3e329e94d83da99430fac1fc83f7192238ac73b8bc7805a205e2a093ba8f7f02ac2154763880639dc2568d068b3716fc71745318e361b2a23ec4c31a72148c24f41f983f214c421d8d9483f30fac298843b03f2389429881f908fa160621f9283007e33120fccdc30a6210ec23e81f91c2610fc3b141f98a62181c2188dc3087614d423e83bf0ab654cc3de87210f761f5c4078581087e07e43b196ad1c3d07e629a87631c2e32cc26195311c665a842cd8dcb0c9a07e44024763a9fe3a4c3df45c589e213cc2778c2e8a6314c43b185c48fa3169c297476388fa370c3b19283293653fc01283eb0f7e205c25687d08f7f32746278cb919421efcb5447d187d611f4941800d29fe526c3e88dc2902f13cc62a8cd119e208fc07f8bc68fa31f4440b84332a661f043b48ca71a0633fcb4e8cf68ec711f46e19283001a009401f803d07d61d8cb4f87d12a661f0439c8769102e329c64e8c5501fe012c9594ca7ad52318a40bcca11a7a350c219969d1a611f467238cb91c8210ccb4e8e388ec71f643ea87690f7654ccb598cf12d5234aa2e2c53108fa3a4ca7f8d4b2d62332c07f8c948a6336542988dc30a6a171425493bb2d3e00b43ea8c950f7654cc1fc8e4c8b8b17142178e5e8b8b39ec74384c32d46342a298cdc3087a14c42178da10b8a169cb528db28b8b14d42e293ba8a6310bc6d085a70a6a33143b18cc109524eecb4f802d0a621f523b1c4c31a72007425045c580723452298c5310f7654ca298ccb907f2313a20fc4f509e2026c2d0841e8a13146c2ec447d994e370cb5796b51a2a36fc6d9823f08fa36bc95f830f19cd11f66df8607086232bc01f853109ea13bc3af87670ec61d8439087d30fa2205c392953308fa16242c180fb0a1217141f58e388b8b144c29880a32a62034413b85c5261a1944b4f8e00ad6b329c2028c62ad670fac63b4dbf8a9e36fab58c4f3080a0fac64a8e4d005608fc5e34caf8a9e36fc21f8ca12d620c2c65756b1880a313c015823f2cd61d7c390953307d632e2b57cca70a9636e2b56d69f095a33aa653cca71b291efe3df9532994f329c6d956ab88763a1ab54c30f1b5d305e27a84f309de305a653c43d194e370c29896a9277600dc66856a9994e32842898d3d2a6210bc6984ca79b8610f465356a79bf654c47004ca7885e14c401c93bb1b425a9c6608caf09860c2c67a8c9d194e12bc13c8efead4f14c401c93bb0a265a96a988dacad4712bcb504e5b898610bc72d56a189e213bc61153bb89520f449dd969f89e213cc3158492ad3b169c69c5699813a028c947553389ea13cca994093847a024ab4ac04b07b54b1601580d5019e09dc07d92c4ad130e8c6b2530d8d6214ec2e240e581ca4c32a0dc5c9283549ae2d485dc99eb02b467a420f801e083a008c011003e0342831d26b04553fc6831830f05f23fc2b42d68513de02f44e45685816e02e452d50639f7a0bec83156838bea4a5cb34d669056d59c63bc82deaaaf1944aab463d8c8218f43814045861e0112b37cd7b251203be0779292acd303bc139478d8f1a5602b33c56b0451598e31b86350e05586e0f387132c360ee2988c1e7262159560f38389076d594661a838d180d58e61c081370d521a8c24f53c181ca4f0203fc1f100fe031c79e56138ba2188225cc5cb2c250f5e1eb84b8ac631794239860ca7d3079c9f48106ac5b17449cc56018e1e11ecb0087f90ff620d441086832c2b1b84307560183d211ec28155ff803e10aa9fbc5f309061c6c0f793f6abe306a47cdc0af013101c624e84dc80df01c4000806e9f133e247cd823d046e) (ReplayFast.packedGroup 6 0x5b0e2f9845cad8312ac92456ad830236423ccc3c5079222943cc8de2a4030f141e481329073145c29283c507925ab23ccd6bd030226440bf8963039e05c428b80210a4a0f141e489932d8221d406488e904e60e243cc8839240224349e285d8ad831c640f586972d8225f423892bead830f1c1e484650bfe17cc486866d13291b4e07b86d2ad7f20e490056bd83da06aab5dc4750b7e5902b5cc72f17d157860f694c2a7a70e8c9e95517a7a65784a8b506b871a4f0a7e5cfcb06163fe27e5d06b1f960bd47dd506b85e60c3483556b78d8e1b0438156b58a9a5182b59c63d09495ac60d3817f18bd5abe38d875cad5b176409951c9871a47227f8c0ed0906046a355c4c50d55395621b8e548eb73fc43ad56ab8b46169438156a7aa22270aab3d5d12acd16d628885b4992f151464b56218bea5882a38c2ad28e24a824e9c39f13a55a96581838d16555186990852f0b524a4a19ec33d28c15a8ea3681ef03be046c05f815ead43168c2d4877aad3b11d423c846b1451497e5f495d324bd2c2e58584711641497e94482b6a12718e42524fb5acea497c849853321213ea65ef8477142d3e665f492889c0f381c7da8e071f52381c21d8f98acaf57d427347298a461ca23c5c78b062559462368b08ac4f03b40738428ac431c6c312561d86a2276ab0ac54d0f1557feb0e829cabfb1ba437c8624abbf174414a4c898a8a3222ae5c6c92a4d56a62f995fcab0b03b42f98483251d53e60f28502a73b16a41488754a0cb1c6c9cc462d88f253e2177c15b20c9084e31682ef0425332e9ce81469097212c82d82851ef11d6e66590948e53098c939448f8096156c1e180270a6607dc04a859f100a1d6c3dd8729091e54226b9c42b2b0235ca264c5af099210aaac0ccf51282109aa8dc0a708a6109aa86c2290f86015c94954ff9ac208fc73e54ed8e4232ea8c9c4c309493fbe17c830b061e3fba7fccff905ee0c248c94ff9a0220bc47fc465985ce1962a41c2150575480e90184af23b54f2e0f080b728b51d365e0942d0b6e1d349e58294a7db0e2c9f6542d82ea0e5c0ce4c4d8a263132a10c091011a27629f7c23f28594f6ea9781a6a7a75784a8653bb8ef20b92878c5150ba9310662090f0a56715342ec47ed817a06423e6c4130d2e05e46b492b30fda06dc3e6844aa70f18ac094951aa65b43d48868367223d04260f781aa8207040c0db8108a61b1c3c3d287a7106a2084b0a868aa60b07341c052db8e1a05dc0c852bf88264ace281948309814a6e21a914c8f631ec442052558d46561291fc47727a5485617d905c8e131c24b1051b7a0121f0c3125197a47e362a80cc26d014a572a803c35725b13e7e11782311de1331e66390c69d77179c72742838e2a140423d82829d67401c25591b69cf73acc75d4e5baaaa2bba70fce1f1cb6452421b915c9cb710cc21e91469c3f3dcc70f8f6c9c9314e41014e1f885e3dc2703ce07087a110492a4e07a44e10fc90a4dcb8df242741a34d7d8d023e7a6adc5a70855341e29385190bb9339e62495de99973fc48cb82f7203114f629e85370a82499237fc5370dfd33162a38ca10ba930b62e085c3185932be9968b730b8630f2650c51b0a26166264ec5210a321662624c5270a321752518c5250a2e175215ec1fd05791e1e16583408b0b51b40d3431fa6d6187a162c15b07561c0c9ff834906ba0dec51842138aba0c7c11b8585101e49f43c38213000e0b12622c47516b9310e2a193db2d2530ce23a94ba980f04a4256862b09312fd62a7952697b3061409b47e18a7208fc6b0945f19491d8e28092db2c8d1d4e3f587e08bfb0eb42fe87028b8b4dac312458183ca4bba0c4c189198907e60fc8c1689db1d4c35b43b58e36198a0fcc1f909da0ed423385810e36198c2a685490c4116060fc84ed0b021b1438e45818b8a13b40fc846717b21604673854d0d86549a2c0c4ed076a07e42a885810cc61b0c74343b589de0ed427884f3185d0ed627684670dce1bac0fc8639076a538c64c84d90386073c23181b90db213cc27783eb19ce16dc36193ef186a2aac6039627146d0ed627681f90d8a1b7c0dc86d909e613bc2758c350c9230cc3338e9d2ca21adc42487ab076a0d448dc8bf489db13b43b14bd386a2211441a95808faf0d44ad444ed83f2119c5e98c4309d918de31b8639193113b62768c490fae17ccb318d7d0cc51f5e27984ef186a30c468f87d698872f4c0fc8c451a2213ac33384ef09e613b474e8d1f0be6598cb288c42988b13cc2778bd3186a13c461781f908ce31142a88549267a30c466585bf098634aa625c18b18ee128c6e54c4583f22f4c33186390c6e13c427784f3185e13b423384eb198631149c39283007a328451b8479186217cc30e966307da076c2314c4589e213bc2798c2f03f218e431b8cc30c6a2f4c61a8c451a0e17cc61885bf1a552f4e27884ef09e630bc0fc84ed08ce1a745e984df0d92312c6658c9d251e11740ed80ed1966598c99c800f1bae4a0c79b4c9d89e613bc2788c2f09be2aac0fc86c9133e2684b2b8bd702823272625c4f309de119c0fc8bd30d92312c2a4933d186211e48348a369897119c0fc8bd30d92327427884ef09e630bc210846703f22f4c26f8aab0d921a744cf89a102822f5c32f96570a5e312c9c38d5b1862162c30e4c4b89e213bc2798c2f09da)) (q (ReplayFast.packedGroup 6 0x1eacb2a88f3081258b2306c11b0e260d9429485170042149428f96e1130a35a430687f10bda1eac48d8aed11e609ccb2a93e110fd16f62458fbe8ac719c44c7448f8bca179c4bf96c5121d0aa6384811b055226544da89ab250a268a154c5bd0ac65b14b6b811b055213c434b848f2de6264cb74880d0fd612fc4d0448f8d2e13c4b6296d7023611d427d87fd091e202c2f3890d250a243a247c671121e19b443b42a982360f141e383c9079626444d48913110a21ec277847509f6037c75d85e703d21f743fa87fb2c824bc440485df087211041548695020e4814247920a8b7b5b5c2de860d135226ac43d846909f607ac6ee87fb2c82177ca1f4709adae57dc2b187090b7a18344d48fd3115122d623487ca8e1357dc2b18709116a17942f6891e916b13d4b6b811b0c1a26a44d5891308d252943fa87fd25e22214405935906da178a442c67113391c2607595f70ac65b5c2de860d135226ac0f59649264e23b2306c60d08d21f32306c11b2de6562a2dec6dd0bca26d44d581eb08d205e495f4563823625f44c28981036f4a144bf411b879226dc2de811b0c1a26f423a94a50fea1fdc3f4882d036e25d445a8709110906de30683c9079631dc0db84e1244506de1e583c918ee26b44db860d137a11d4a5287f50f92158c08d85bd28ce055c4c584131b164fc449381b704be592447d415789f25bb4076801902ad22d64db860d137a11d4a5287f50fd2046c2de83c9071a22164e091b1135a35a4afb898a8c1b046c2de89b7078e0f241e58d55131611a430689ad18ee354c4ba89c10e1655bc3fb882d239216f4242811b079618344d68d53138214a428b8525078a147c1e485b70b863cdc06488f88c1b26dc1e385bd1aaa262c234811b03de12ec30684e126fe1fd43e48d8b124e03ac24296210c5b103408e460d878e16f46aa898b136e0f24306411b8b7a26dc1e383c90c5a138c4d6811b1aaa262c306c48529b5046e45a862d135a05dc306811b136e07942de89970a52145c292851f137a5b5c23a8c330b0206643fa880102821f243d5828b00325bb45ab898b1ac6362c47c9409124d18b6306811b116a26dc1e483cb18ee329c0b8862d2dae4d5c2c0462d92ea18344db88b503ca16f41e38d55131611a49ab94308c1b046c4db85bd07920f2c30684e318ee329c5ab81cd25460d2c9b9460d936e046c29285170a52147c45a80bd11f24dfc3fd88210e3202bc1e283c9263a04cc2db85d1137a158c306411b936e22d40f285bd078e0f241e589c109d6548c91187f50fee35543f4874f13161e244d68c771b2225d40e181cf285a02bc242811a8b7b2214a2885bd136e11dc0f484fd0ff658ac493862d13821c2c2ef87f7105a0f141e483cb1ace47244ba8c7709c25172316d62b124e2214a2885bd0a4a145c294851f11f226dc23b81e909fa1fec41096c90e3218b44de85d129e15b26442962b124e26dcb18c47703d213f43fd85df1acd58ae4db87192d8a262c44294510b7a149428b85290a3e23e423b81e909fa1fec41085df078a0f241e5963129b24d644de80af1bc653c42e889c109c20e34b7e54f1878a0f248a8843722c951464db847703d213f43fd85df0172514449396c529b2262a2dec88529e216f449354f1936e11dc0f484fd0ff6177c1e283c901be04142208439228d16f629285170a52147c47c88850b7a26f42db94f12c561c6cb64562bad8a262c4db888508ee07a427e87f50fd200841e2801307925c0427089ad026635a4067962b12e95c061e483cb09ba335c26a54f18bea1b9cb8093988b7b26dc38a856308ee07a427e87fb0bbe16f449396c513163774a1fc43929b116f672785bd0e2a11dc0f484fd0ff6177c1e283c707921f7406f9445088210e40838ddd240a32ec945d28b1949498e1dd81e9050650fa911c5290a2e198c911525987920f2ca785223937a265c1e283cb138228c42df9259244612a493146ed873e1bb2b76c3c707925bb2b82c71126c5225e07080df11465b1444b570383de032479e57018812188ab7fc67113490a0e0f482829ab30e741aa8d58adfb31dc4ba56fb8f560ecab7cc2c906255bde1b0831aadeb39742058d50ade719c44d056f1894e2692b77c671114d5846b0887f6825718cc09556ed81da1192b75c7170c1d5ba62f285e7130a5b1448d53cb88f24f2aa8bc5e708ea5902a12c477033120f605b87dc8f13104c41e41d383a61c0a163c545284904ae0958367058e1e2440353d382fe0df224dc4f309e2126a982d3d32a2d19d633a847b28890d0e164834306821bc498256e78a8a08122b1c5e70bca262cb628926809b158c02656e58de21b2a991c35f042a0922485c1e90e3211dc28187fb0bbe11dc0f483c7078a165c20780630f5a5b84b7296212646242ab72d3231319055e0f78021002652d40ab94c2abef0f1c1e495f6994f0f241e58ca6adc707a408256df8be60f241e396deadc30f1c1e496c2adbf11fc22e55f7890257dab6ec08d29254c9eaf3840b264d5b6e2bf828aadb30ce411456d7adae26dc38a89bcadaf1c3c38889b4adab0f244c689b129b626eab69d27929b15b460f49640a4a34944909843524795b3e1e483cb1af15b3623b846d13095b26b648aecad97174427056c988124e62b63c2c906294ece0f493b2a4f702dc93d56c58bfe0f1c1e480f708c9) (q (ReplayFast.packedGroup 6 0x4c8c682448b891e02cc0238969091625921ddc0b30236145c1e283c9079631dc1dd850f0c9616ec364848f09c652d466a83512242449421a8eb28c97143c1e583c918ee1382287c3c501660f2c9d843bb8776143c2dd45eba2fe45cc254914c8b770f14059856387963f92287c3cb079231dc05985290a2e19a4331850f0d3e123c245856312a1123e1e283c90796452c8af843522ed0eee1e583c918ee14a428b83bb0d3e123c334850f129a158eac884e3078a0f242afd17d25364582287c52901660f141e58d112761123e1dd848f0a1e16dc24689a08a1f02cc08d850f0cae253434f83cb079231dc499959109c61b42287c3c50792459c8c2843522a50eee059811b0a52145c3318a31134a067e32885bf2309055e1aa954a8167264c0238963016626640cf899502361c3c0ab88a507960f2463b899110b25c1423a87f50f920eec4868d8b24c625f4afb88748777011c4b180b31332067c4ca811b0e1e055c1e583c918ee138c1dd8991114a5b14a2c897d289e536c4988019090d055e0ab890d2d8a52a44c9897d11d207ac2f2964882af264c23a84fb0fea1f241e583c918ee264442c8d8b24c625f40ab8874877755fc41c419f808e258c05989990d3e0f2c1e48c770a52145c38d819f0ba2439c36786490cd2138c08d8713008e258c34f85632b22264c4a5937f06a2374a154c0190c45067e08d871307960f24023896318ee264447482a9033e2292154c8e9016626641e583c9008e258c63b8991004214940bf946704e25b144c9897d0826011c4b1811b079244dc679839906a224c4a7e894a833f05dc1cf87ec8167011c4b1811b0e0e1ab405983cb079231dc4c8899309c21e64b8287f7105a0e8ca3c40b387960f2463b89910d5a0f142db899309c204cc3cc80af02ee0e8c2c040478552158c08d819f0e0e14a428b80470cc6264c2f5864f0c9602cc32684ef10b21a4c1dd83c707920f2c2dd86b1087610d4ab787f523d247843f488092802157c8058e850a1d02ce02385290a2e198c059819f02361c1c15485eb114a0f141e486550b6e16fc2e186b1132a23a43cc91dd23aa13847c584312e0203248eb86e710ea37142049399121919564c9864da3924ed49bf45eb932617ac1e2838d23bd17ae34983c90bd20e348f745e9885e10d4b08956e8553046c0cf82a9036e5bcc38381b72ad62f4c4aa42a98bd217acb5682a88bd7067c08d86510e0e011c275815b036e55ac4d08845106a20c41a58357119e024499f45e9833e046c32885290a2e011c331917f008e1382154c0b30236067c45688a5036f1a4c0f5906a833f011c4d2811b1332067c4d892851375067e02380b311720f2c15489a509e6067c08d96ff0792330c0db89bb0de22634388846909f61fd440088090f5617b4495901f200e2362154c0471376011c08d8999055226c494289a48553046c38884ef008e257405988b9033e5bfc4cc885b077606dc4c6846909f61fe43fa8801106a20243d585e50bd217ac1a88ff32de2195432688050e4a401c2c141b7808e02cc45c811b13761c4427783c90796330c379819f2dfe0f1cb62845d1256119c27d87f5101211fc2f389be833f0f241e5868f0d2e330c4d840b3836e0e5c3498047031e0aa427485290a2e198c08d819f036e0e5c08d870702ea264c0f2949925de16dc05780b2833f1c1c1e283c907961944923925b244a1adc21b84ab033e211a0dbc0470552046cb7f89b10d2e26ec3889705233a1fd42f087e91ad22634b7681b68553063c02384eb2e02364434781b707160aa41e283c92d7d0aa628b852502a617520dbc38b0042004c0c780cf016616dc0ba8047023606dc4c989bb10fe1c1c3288b46836f05d438881e5247e526444440b3808e063c2759200808f02cc0db8ca702e2046c1548047036e5bd465340b3808e06dc65381cf0796354c08d88ad0cda02cc4468709023622b4047840919e60d54ab6889a8e13023ca49466d878e0f24233846908be228a059c71109f61fe441a80b31162054e24296dc81675bbc2bf866c808f06dc1e58d5302361c24456885f0e2207a49d488010f56401c38483cb036e354c42f8897115a07a408d871127521fec2ef87f508ee13bc42a8ca702e20eec453872b020e041402380b10166054c391c72300d91c260db8ca7039e0f1c1e4870908ce117c3f5d6cd10fe11a4439470982361c4c1c581e30e1200840db80130796354c06796cf194e05c429487eb101a21fc951942f06964774688831a901b0f141e580b71e8d1fae08d85290a2e19a43f5893b247e21a23f5c355292e3d2c43f4709836e329c0b8811b132621d4388838b247d1a561e283c90796483490d84130c1b122c4bf45638ac6046a154c0af0e260e2c0c841b782360aa438d81b713521c4430688ed0ba21a5443d81e90e12119c28187f50ff620043e485df0f56401c464859708fe4e644c08913277a359c21c94f08e131a544d486ad02361c4443d96e1130256ac40087ab1216401c46446958ba2046c4d48711110a4dfc3fc8835090a5714b0988c90af219b61ab868a8c1b1c44306887b08ee07a428188010f565952306c3c71aaa2604234851f87120a320dbc2a90a3e4dfc3fa87e91ad25b7c08d81b712f9147e154860d090a183408d871308fe21fc233871b0a52145c292851f130a35a43e587f11236) (ReplayFast.packedGroup 6 0xdcc40286ed85f61bb2406c1e30fd61e8c41683a30d224ca449148058746078c0ba8197015e58923f6c17703fe1fb43a7c34b0e9e0d5449147ed925224743ef890103fa1fb440294f68fdb16fc3f489070d260e3438b94368fbf05dc342c1ff063105de342892902ee0e8c1c688950fd2241a0bbc91d0d0a1f7c49486490e2e07f40bb88950fd2241c2df86930d6a21243d587ed261e20160f3886501920a4a3f6c1ff09db0d2c1894177923a1a1449486490e2e078c3f6891102ee1a4427647ed83c6247434289290c921c5c287890702ea1a4c276c4ed015e339a3efc917125224041ce864903d61f7c44a87e9120e1a4c3f587a3105a4c623f5c39d03fe07ec987834b069a4da448247e983fe07f49e947df925224041ce8cb48d0b247434289170f3311d414646858c921c5c0ff81fd26de241c1c3890112460c4c1a5835d06c2241445e86730afe1a1441d87ab25b2245a3c4c0c92c491dce0fe95de8e9f0c54480470998920a52376c1ff1ff24212287c18b0a1d1a560ff81fd26dd01ce00981f10d2a01cca6f9419291d1a560098119272a03a4a0c467780263102336c2d5070919562a295da848f15ac12393468c9f0e041be85b1257118b607695208c1b185430d96628bd312ac8e545bd8a8a14dc82c45bb979e11ec5094563a2d245c47f1877320a514a601b8e708a4b071c0e781aa8a2f45ac8b0842f2299143e0ff81fd0d520e1226bd6072c4912de26e84d70d3a13aa1e5c3cb073a0e6c55443cb97aa0e8c54043c99622293ca888b16878f3dc48a3844122c90f162a385d48777085caf9419f8a820f420cec47b28b5055e33b85bc82ab179c8cb964282a7414c647914882673e7c663411b8f5a50a4998410187464d62059c5e72d75011e12a82a68043195c1aa961a802702cc01085290a2e198c0aa801308ce5b84023811b078a0f241e5815318ee1384b6a81010ca210bc912402182aa004c23396e1008e008429283c907961c6c099815318ee138ca3387eb03de055c0648271274603ac31641578e36119c0108525078a0f247c285d104e2569c9d1415392da11a44b04133ad9e004c0aa84672dc202cc09984691302054c217869482a75b3c0aa801308ce5b840998469130202cc1e483cb0c1a4902099c1550026119cb7096cf016626a44c29259134104061e283c90796483492084a9248d004e0098101078a0f248a3410180260f241e5915f0166004c25583c91fc1006e14381f480270554023811b07920f2c0808c7712da1c4427d87fb0bbe055c0998ca712c2004c21b815329b221ba009c3cb079231dc0238d531142079465381710d3a046c38884fb0fee1f1c3a784f70036055402388a121ce19242e881d10e36046c0108525002609d42fa93990e0615e43379366802705542e8802100260a640a980ce80370f2c1e48c771142006c1e2801311c63eccabf80bd1eca110c140819c82af046c02383cb0792040463b896d0e2213ec3fb882d02aa02cc2948517078a198cb8089790d1e1b9c37986510bd21acc90c85b70812187a080c1552dbe0402099d6df02a904060598047023614a428b819f0e2213ec3fc8835020225844c0813309c6138434f81570c9219a4ac88949036b19cc1a8868682af0f142b1413382361c4405985290a2e0f140998663131a194434885e9244904ce023896102aa1c6c34f86cf0ba2239c37683bb11450406209810112a2123c08d4101808e104c4b480b3023604040da813309c6055c270413382361c4427d87fb0bbe21ec2dd88ed008e25a40aa80b30a52145c01083c500260f241dd88a9019e02dc0998f970ba212a4331917e877705fcb5e41b5808e25a40aa80b3023614a428b81b502ae198c27089b10ca2121492941b5823622140aa80b3078a0f1c27188a9090a023420792130af212a49b341578d3e2214ac88157126d040620983c70796046c442871109f61fe441a8155078a040443d8485011a492420784e30af2165c287868a8203104c1e5899d02361c4427d87f90fc6221425b88010f561fec2ef8155078a16ec4768101015e10e421b83bb2d96487a080c1b5037a04040318d67200e244c99188c88b7702e4a6c419f9352104c4c24155808e0f241e5819f12e231dc879819f1346067c4da96d70b7602cc0238971023619c4327815508ce13ec92287f906961f8c25b814f0c97102c99f4155823602cc0cf804712e20f2c1e48c770b7626d432783c502aa486c9059211244213843648431243d055608d80b3033e011c4b883cb0b7626d4327867102fe14a428b864b0cd2198c99d94fd19aa25640aa93b906a2400a327c67107960f2463b89ab0ca2195c4df893f0d3e56444ac85bd0fbe1fd49bf464b87920f2c921842f249916ee0cf89b5033e0f2c1e4804712e231dc4d588b102ee02cc08d8021078a004c388936309c61fd43e487e90b76247cacf89892bee033c44183bb016e3e5c25594248b770f2c1e48c7713565b144c4944f08d21e24a6d893f0dda26fc2438019281223da287c11b06960d5c460848b82b64cfa1ddc3c507920f2c920921b086e3eb20cfc0b3078a0f2c0cf848b2761067e1dd80b3008e046c29485170cc628c40cf897889170eec05983c50796122c7f2448f86a233ca245c11b008e008429283cb0d92122c6a9896d114211d44a3937d19e6238c1ab88c50122)))) (q (q (ReplayFast.packedGroup 6 0x1e840e08191101112c611781ff03fa026c9b7817704ae227c1cf964b0e9d08be0ff81fd01364dbc258809b03fa0a542e885b70982143c0bb81fb09ae194c0f5838b115e222c2f38475208643041178ef689af143c0fe84d68983143c0fe84c109af22ac1c590f68983143c26b809b03fa1304b1282950ba216dc0bb81fb03d6194c1c588af0bce11d442f8ef7022256da329c1fd21ed135e0ff81fd01364dbc26b84b08a1f143c0ff81fd01364dbc470889f12d618ce0f281ff03fa026c9b78177052a16dc2e8951712dd143e13b84c183fe07f404d936f09631fb487b409b813609dc0fe8d072cb50ec63d483b084fb1e9c41087a90e8205dc0fe9643277e359a0d9c4f309e2266a04dc1ff03fa06cc47e809b100a0e8c1be817f1121026e13e809b06c206cc29585190962237213ec869013506ce04d81b31bbe165c26041b38a5614641b081b3128a09f445b839b0963143c332914284fb2514b1280af0fd225dc1c3827d137106ce1b081b30fd212c41ce87de896358940d980c90fd21c341b0834b03fa0a542db80af0962143c31986930d6a5bec4244633ac4a03243f4818f015e05dc43681711b89143e0ff91a2896305dc497886701be34ec23b893883671c341b0834b2c4a02bc31984b103c606cc32989350a1e1d34497465383fa0a540ff91a30e1a16dc8d744b186c218cc44c852b0a32199425888b28c670e741d188988b430d8418944b18ca6450a1d9c1ff221d0dce2cb824c833707fc0fd81fd21820d9c862417186e625aa04dc09b02e223f445d88e111e21c341c684ef03d652dc3d487a102ee07fc0fd81fd219243dc887820d05460a841b788df29ea07040c8c66f2b7905c604d8171032226e41c6896a832335140fe878905261c640f58177015e066c1c68191290e21b20cdc177110e037c23b94ab0a0505c60b8819b116e26e4b1280af04fb1c640bb80c9110e11dc6e2419b8e1a09f43d1882d033509f60ff81fb076652dc1a5827d1199066e3868171013607f40cd94750d710dce0c8889e833707f4349896b113e0a341498191819211dc43641718136063c6a2817102ea4d644b5417182e206443d4884c8323026c0c78d4502e21d441b981ff03fa21343d1882d032225ac258819b015e0a6c2db86bb0c920c644978fef0dda41821b9c1ff11c223c4386884d0d2605d43d487a10f461d443cb882d03360dcc35b82fb0c920c6446e44c183fa1c220c8c84d0f4620b4386817503fa47249df819082e3026c0c78d4511fa05c44bb41f58f521f3c9de417182ea07f44dc87192c6e064204dc1ff03fa143c1bf837d0d0a1a3c0b881f511ae256c4d7834f013613043f887ab25b226e204dc1f511ae1a144ad8177041a07fc0fd81fd219240cc86090c50b42026c5bd8fcc83eb05dc0ff81fd06fa05fc34687cd0d0a2034106850f03f6139c86940038c66000c0fa480d874622723e6c3a311151a360bb87cd0d1a083440688ba8f9b07fc0fe837d02fe0dfc34786850a1e237c4a7889d03c61f32406c1ff03fa0df40bf850f118e222c38681e303651f3696d93bf28711a360fd81fd03fe0df40bf850f09ce4382342c1ff03f607f41bf837d0de253920cec5b703390ca61188ef284fb0d3c9b4895282ef05dc0fd81fd1cea09f215ec8bf069e24b2140c1fb081655da13ec27d02ee1a1442d848684fb05dc42e827d0d1a203415e847110b6220213ec85d02ee0a0434281ff03f607f434694f325960ad437c85e10de6220406c81cf293e0e14436871503fa07ac1948863071243f4829827d207d0ca60f5886d10d613bc3e681ff03f607f48c791050652437a3e6c86d10e207f4418838d2c4a0a544438d2923621f3443c486983f621960488248850321740f493df0502217e0ff81fd22260d9c87e428182ee217414081ff03f607f4a7992cb056a1bccae0896e857b1a140fd81fd2596261a140c1e927be1a140fe82bd12be0a044709625052a02bc2db8dce850307f442f8dcf05020a1c822485f83fa09fc142904490bb05dc342898310b626cc2f284f503fe07ec0fe868d29e60ad443e880d0df21bcc06c81cf293e0e144a9896b03fe07ec0fe871703ce444c87e90cf06530dbc193c371064e0ca49ba485b83f607f496548598cde0d2242ac70d2621211e0ba923e908b03849f4480d82ee1a14422880d10f921160bb868508f611cc4c1483991560e2c4b5483190da0e2c42e480d88de21c2402c38d11c11fb63f68891071623823f6c389073e227a3f5c8f5071225ba15ec1ff03fa0df41bf81cf0de60af23efc945071a24ba3a9c6930826500234bc38d2b251a1607b85ff057912fe3a984be82ef1a5c0bb88db03fa1d3c342965a8e9f07f4a5e468582ee146429386850bb11a5e0bb88db07120e84483869512511a160bb81ff003e149c34288951a0e0044ace93f7120e245c48484290e3207ac23491b1122205e434b92be8d0b05dc0c7964a82ef07f4342889503c605dc494870d07460a4c0d980af1222143c3a6890682ef1dcc0bb41b383fa0a5414985b7015e06ca342c7e9120e05dc0fe878910ca079c48b871908ee140c3fb882d052a16dc2e891c9125105de48e81770fbe1a54483874f0d0a24023a7c74f070e245c23a929c8e9f07fc3a747df82ee24a43f6889503c60e8c3ef89010fd61ea43d087510f2e2034488850f120e) (ReplayFast.packedGroup 6 0x50623acc01310a11d5e009938a8e9f004c9b5474d80263e323a1c01325551cae00992728e13004c90b415f8026057a37fc01324ed008e00980228a5f004c29740efa51256047d280ee8ddb485482346d78efa4b9236ac57f26191aee379862483a707440e9464d8e1a19321b7c1e506dd1a5e0f383b887771c3434b407580ea0eea35cc70d23911ade2f396ea8d6b07ac3b1469381e655f20d9c1b31db91a3e0318c868cdb060c336468d80725b9a342cbdd1a25194e2fa94828c67151437f40938a72024a2dcc1e72c8d06160ae878680e30614038456183f233ea295c1f91b4d14660fc8e1a898307e464044b183f239aa209c1f91bd50f660fc8d3687af07e471e43b380260a7c0bb938286e307a4783436f8e1652621b4c0391bd10c9e1e68f26857b59dc3de42a3847e4b0a150c70d2ad5095e31c8d84845f1c4492241b3847623520cec23f1dd9066e2b7939a82f303d4b024171a0d255920a7c7131fe504ce4a093f8813704cc8199049046a3afa00fd69120a500460bb81fd02e20044a25814f02e208bc04d801f27ee05e44788863032307a423b93de82f3026c3b9814e803f053c04d81fd2bbe026c1178527003e10a48d8817111ca23ac2099136829f05e40a7822f0f1223d40b8879911e105e60fe814f045e1e2428c852704ad053e0fe814f052a16dc149817102ee07ec87b90c9054605e44408191207e11d443e419183d621f20bcc1e703f605c486481fd21ee0ecc6c780af02f21c5c38c89b282f305dc150801106e20a8c1b78171064e05e44ab8191136505e623c8742829f05c41d98179002205dc0ff81fb03fa218c47a80df0bce079c38b93eb21ee43246c787a106de0dc439583271012053c42c88de82f300440b8817703fa512a008c1ff03fa026c9b78179033623840b880110e9d066e0fe829503fe07f404d936f02f221b40b881770b6e17444b785e708f2565a0bcc1ff03fa026c9b7819b02f207fc0fe809b26de25ac0b8828c833707fc0fe809b26de05c411793f712d606cc1464171845e07fc0fe809b26de05c40cd819d071205e49fb81b392d611a44af419d845e026c0cd819d11e205c423a846911ea4fdc472419b833a0af442b81ff03fa026c9b788e102ee06cc2f3860302e2146429381fb0bb20f5c1ec836906ce12c4088871703363ba48218d6d22060124118853f0b7222ec2b0824d0af24a32258c19d03fe07f404d936f057a23841eb822f02e212c40bb43d987ae067415e81ff03fa026c9b788e1045e05c40bb83d9096306bc26f88eb0f96120447243d987ae149c28c819d0366180c2ec81ff03fa026c9b782bd11c205c407d81112236411c0cd963d1ddd0f5e0ce81ff03fa026c9b782bd10be238215ec1b30c06067428c852703fa095e2ec965a836706740ff81fd01364dbc15e81b304ae0f5c1c481eb12d5095e0bb85190a4e07f44b785d904ae442a1ebc1b3045e026c0b881ff03fa4dbc0bb801f0a4e4fdc21491b1071225ac4af93e512cd0af60b8819d03fe07f404d936f090a1faa0d9c19d02e208bc0ff81fd01364dbc0bb801f0a4e238447a93f711ca10a48d887cb036506760b88789045d05e64b7847512d505c60ce817102f20e241c384c1117612c446e429b88ee1e4a0d9c4c111d505e60b881ff03f60e1c0bc834b26d20d2c11681ff06260af20bcc1790f2611dc319417982e205dc0bc8953041a066a0bcc19d02e20e241c3863301361c6c11788f10ba24ba40d98179134d06ce00981b30a561464293852107b223c40f3817701be026c0fe85d1053602bc49c899f0ca61d64395875708ce11b43d087e713060ee42f9845d0daa0f5a329c1ff03f6053c1ae83408c6705c404d819d03fa0e24aef88628a1f104c9ad417183fe07f404d936f12e607fc0fe809b26de21b40ce871303ce143c258892f06aa0e641dc88e10f521d040b8450f83fe07f404d936f10da079c0ce871311860d5c1dc87a90e8205c447080110172135e7b182791e9905c6117818f03fe07f404d936f02ee174414d80af02e2359a13ec479017217043a1419d89ae067426b81ff03fa026c9b7817710da25bc497896b03ce179c1cc847b11c209f4b23835512e506760bb81fd07120e1c49c886711ba24f438c819c89af12c428784d70c66234a287c4d703fe07f404d936f096218cc43088d10a1e230a319c1fb0b433e240b696968a1f079c389817703fa0e24287857f1176589414a80af0b6e11e4a2d419d83d6589414a80af0339143e0ff81fd22320d9c88044d7993a12c60ff85a0845f07fc0fe809b26de143c41c84b1045e0e2c319422f83fe07f404d936f0a1e20e438c84b103d613bc32984d7045e05dc0fd889f115e11d41b3836d0bce0a5486285b728d60c8c77b44d78a1e08bc0ff81fd01364dbc0bb81fb107213bc0f587190ca6135c44f889d115e0db42f3847529761fd440088090f5619bcadc92d889af07fc0fe809b26de143c41c86530e3207ac0bb838b12de179c26b85b708ea1b5a329c4c10961143e25881fd26b222ac26089b30e2e58dc0ff81fd01364dbcb29896a89af3cbc25844c18ee6026a258c22f03fe07f404d936f02ee07ec25888e1112223c40ba81e509820ecc864837105460a8426b819111bd135e0bb82a1054613bc38c8326898307fc0fe809b26de1fb20c8c4ef03fe07ec38c94b70f52)) (q (ReplayFast.packedGroup 6 0x1fac30f49758416025c3bc833f12e7239c2974971845221240af81de92df071c0d54967807e17d465e896712dd23060d281a303bd004e00880eb1182004a4b7c0d11cd203524b6c8c525a21382460c5f527c2524c460939c91d70e844e945bb8b762f42123c5f5197a00ec42883ad00224e74475818302be04b412383810dce18924b5c9311f8525a61cf83a114ad259e242895a808b04a402249658a9a252c2ee4963a3d647ca4a5c5cd0e36183435e894a92c30b6c297492b925647da4afc6c311a125764098465090d16762ce8d4692b700fc068473180221cc24acc03f1cc5255e288822a92ab1af4361870292a701242ae8d488f4f56943d3464f8076014c327495182c605a40ef464fa572028428d864f04d91cc63988382929f22fc115494d91aa03424a5c8bf0a5d25267ac86811eb5193e00880230456060c16a864e925f21240ef46ed925e1bb24a3c303060e41724a2c30320a524fe1d482cf11aa008a49ed35f18f62cda49dc5ed1bb924e64f8835113f924de0c484d8926b414c7b98285227124ce37486f90c4524c61818307215924be1878ff8925b150c01a8e2c87870efc1e1915684f73dcc829827b21f924ae187900c92531de417044d189a2074a493c30906163fb2491c1870306008a48fc8c9183924767ca891bacbe45942179150922f120c94c415d82ba04da489d305223d24460e39426921f0eac0ad81de921b382c719490b83e203ac0ef490986ba4cfa483c05b00ae077a2fbc1cf25ea47042fb8462920b04d43228c9a920308fc644413d8a8a04f247ec46b18891fbe2a0939e8e9712bc3f7874b033d23ee07b8d5c91f302a40ef48f7861e4a1a47ad05d11e7460c11f8f0291e310a421385af09b1080e29f820280b32be463d8ade8013002402c44bf801212fa306c0090c1923b6004967091d70024a3848e98012559a473c0092d55239600496b291c70024af048e180125ada19ec0090679216e004885a91bf002466f48dd8012406246dc009277517f600485fc858b002416248d98012593246bc0091449235600495d08c7b002431e48d18012598a467c00920c523360048a829193002462848c78012343a462c0091b311de6004877891870024a61412f801204ba460c009276d0146004805085670024159469b80121a6a3a6c0090e9922fe0049342917b002495348b980124b52381c0090e05077e00481de8f6f3174b4d465b8302137ca4244f98e0e55a227bc35719e5106629a87b70cb5002627b8009085e368c27b8009087a10ec7148ead1999002627b8009081a36ec29b840b083113de6cb84050011125e23d8b08883322f467e400989ee319427c88b91b6a289c6dd84970012106466e88bf047e33e46d748bf8012349c29b852d1a7e38fc7308d4f05f6346a45ec0090a5a399471f8e611cde0bec6ea48b9881236a227cc4f91b6a289c2178d96916f1d843928d46916714542cc482b81fe0672408c02b1b8d1ede408882a89ef38ec6da42fb8a820bea20ec51d0cd10d9e01594d325fa22e20eec83f117100261b3816d001231b462d830918ad002645b88b3001236ec68b8cdd1166077420e82e70612380c27b8551117237dc39c84ab0f6e210245bc8b306ce10742a488b719aa346a45bc8b30a920d9c20e82e709ee33541848ce0916722cc6a78e0f06123432459c8b3116d22e60158049046201b245bcd21061e33a2459c30b061a334a458c2451afd07762448e3f03b922be00e8272883b10741788d16883b0afc20e8ce8915b002c11344f78cd218ec6e442fb85f631a220cc419006e00b462b441999da00a4639436786ce106467182fd19d10d9e68e8cd305fe3482001c36700050be601b8cca83bb13dc0ee8e3305f23402455c35717e5226644c8c1090bb07ac338885c91531fec2ef96e289f313dc27c92b485f339fc1878d3e83bb07746868cd305f233820eec1dd1bc20bdc6a748a78a4614542ec48a58a9e176224bc0490096125a451c00b1bb50fee076848107f6118a450c34706920d74171489f8e36522a44ec77310ad226e1c692a2913311c42398c24912f4e84aa98226912b1c6c2e887e90c452236a8482412515222e18393869113382c17248878a92045a442c18b0d52382c1c0827111074b3c63b488182b60d2243fc5f308fe507243ed3251ac121ee3fe850090f33fb47eb82f91f7101760e881c92be1016602e805890ef02dc975487583161aa4a7184a3070109c605685b304e121ce0f69351034d21c607a802290df060426f96bc90db0e7c146486b88ea525a434c1e92785219e25c8267188e14ba431c1ed039a069c430c0bf018a1bfa42fc47b2765162623993ac839702840e5449982521262290c5210ad615a403080228b0f1a7436545058b1214142c344bf8ada57920abc4bf02ad21761aa938e8027004ca30485b80265a8a42cc0132d6912e600984b890af004c7a2472980261ca2352c0130d490c7e009831e8313004c0c44585802616122e2c0130b89214600995ba9093004ca36458d8026163241cc013284520c60099376901b004ca0d480580263c723f8c0132c1d1fb6009967c8fd7004cb3f47e9802658323f3c01328e51f9600995e28fbf004cae347cd80261f9238fc0130e3d1e9e0098c8c8f13004c5444787802653823bec01329891dce00993208e63004c39847638026) (q (ReplayFast.packedGroup 6 0x145a398c65502b607c404684851b460d7431680130e6224cc31183490e36221c20184a31f563f943ab4731811a1214a498da303e2558432a937b0c5a004c6ab86170b160d741d58fab1afe00443988c8d16b20ca68258329219119569bd808d03e20d2c31680130ca904de31c81369b530044663852e9b4702349cb8da3045a435404684852ac24b346d3d49b081d368e0469696884f02ac2134d99920e089a6cbc639063136462c8852e9b0b02fc06280229aff56645a14947a35a447c4a38fda9ad7131427047578eae2d82106cb4b041a2cca343c1e307710cae339878f106a0cac17a86869aab2344a8a4cfda1aa103a673c35319cd33e61c58df2999b0e8c52d4c9d8d3e14c25adc79316dd19566798b3316d22d2c5ae820d0caa535a5a7d54d16e1254e1ce839b14d92326464891f923e420411d8f18923f08f41208ec4919346a4836823f1e1122fe45f8f19046a438a45fc241046e3b7a44bc4af095a476242dc6bd0bb91e061ab834f169d1d5e2348b5a8cab1e049e0464fa9f60fe42bb442f84160894203c097117d0fee3c98b42848f484c98e8f968027023467e82470b8e558424283fb080e004c6ab8c9d27fa526cb13842e880f09dc04684852b36558467e82471316524c48f871b0c4a17c42f992e687f70234242898b19fa091c38d9561002225ac13b80fb20963bcc20386130b16004c1fd8757112e23443bc90c919f2450c11885432346019a203c485011a091c38d896b0c0603ec9d18655227d004e30b85470c324dec2b58012848f33f44648619048e185c2a3956104ee162c0098d57080e32742ee85a7080610be66682792d024132203ccfd2ac223242a382470c32185c2c5801312d603ec89c83fb1aaa34a489b842f080644ca1fdcef320960fb486a864f04624322123c8c9048e558467e84070216043c01d86130c2e151c30c80770b160fec69496591996004413b92bb0bba16944738e511536216c33e48c9811a558467e84852926566c4c588c91216355a464c08d090a262cacd94930d76558467e896b04ee180c07d93e12d160e0c32a8a9b03de0314464875d0c5a254c1ea840e92a70fac9c64655a0963bcc32a8539005643544a990c8848f5584088810f19fa09dc6ab824726f5111e22391369ad341fc78b823f23fd2a2e1cc83a115150dee1bd813105c929f61c4839f14f9353e1c1818312520dfa354c6a92ab135261d5815f0046077c09883489a8b008c6bd80709a8306243df4d3f803a35ea69dcf0f23a208fc8394d3795fa2c4444d8b1698270f246098edb1d5d26ee16489ba98270f24757936d2ce6304a693cb2315fe294438996529a43103c25f938c8f6f1edca664d1d91a2198a68dc0152971345e24e92949a1f17d484e4d0d8752077a683d3011de92be6165815c80b32be402c4cfd890a33f4310461d8e3618743798ec2949729541a88a4a9a0b1bfcaf949538472254a680c5110a3a198a445c029111533f61fb8d550806121448e92892cb533ee48593a095370e7c54d4cf98096012486e4ced8b621c0a674d11f20920a1c8974bf387520ddc5f94289995236f41448d1280b30164673c35705152bee57d83511655338eb2e91508cab412c89f8ef3047e1952670d04b227e08fc7794cdf8ace19f254dc38907422a6a66ed17b22561a048bf4cd3843632324b5c96b2b8a526c8348485011e165c20793530499333687d842f21f1324e7ed830f22851956825913f1de644d429c802b24e9193e89c904b21923bcc89980490a8a195464982e7085e44f489b95130146169c69c8fe4848f091c3274ccb9ad609e46894cc791a21de418c4ca7a09209e487a4c9da0a609e487e44d7a97a135c142827f2085320613b951d1901323e88f8f69050a4122646c5c70b9a1c244df484b9096412c7b5828922810aa638d82a8990f1c6c2e685c4990335aca5f8ca898e714dc299915092d7023c83a493192d624c4182902698db2684a084c698a8e1772313c1d50c4e0aea632c40d12213126624824898bb02a41394c5b918e4bb262bc07728151a9e387868a8d4715042a2920f217d0e161c286a30d4d31462a488d10cc931262b588ce988b239c2ec49b187521c0c45cc8b9136131062178fa297e7077c5eec12d12512f4e38d861e81ab235406a4b7b8c7a4ce25abcc9b066235025a3c1c903b6045235dc6e70d752b7e28888ce9513234433485110cf92a0e4838222946307bc0d44a27917e233a4f8cd4105c11f5e33987d68cd719ac0e389f0944b044c08681de93e3556c28d88ce93a714e4a9a49c1838e4a424dfc9a10e050ade1d682b72526015c4dc49bd80ae08a24ddc35d282126e645f8228936f07940f089e4936b1c0c45f89a1045126ce2d289b18d4614ba4d7c52304e526b64e58a2f2a2228d24d5d29d179d26a65f09352911b1a0444646a78d4e14ba4ccc51b1331269e511846f145d269631e89a3825e4ce24d0c67b0cf214ba4cfc6ff03bd136e0c484da933b09cc29182e4933711d44cd45af8b5e1c0a4cdc47714552666291867c932f00ec0e549958cfa1c0a4c9c5a90a5d26464768136931f11d450a498d81524a824c5c1c903b604724c4c0a501f1261e2ee86990a5d084e34085350425261647388e10bb9260e33e88e093033974713497f881204624bec0110e3620c436549798ae65b624bbc0110e36) (ReplayFast.packedGroup 6 0x162424b4ddf8f9a118a6edc773057537567bb9059050a44fa6e9d6a10ef600642ea4c458a9a1b0c6224dcf8e96411a284c5110a11372610f852e9b8f148c8784dbda1aa15d40994db59b02135a6d4cfe920b20bdc88c4da786621de438f4d51a2a6459c21b8f7a99a7428484784371ead32a68928f69086e4482445c4ad111522860ad88a08a5312ac294415588d6055242cc01110b11616008858494fb1704985419394fa064a4a9c39912a515c62b8867c94fb0e6453e4bdd83ae2f72335c2ad0cd51e9e30987a68e9700dc3a541b58e2606d2431c01110c519de34a867690af53cc42b47298a261ca2395c0110e55051631d814492170eb4485490982b62422443c311110d1a8601c94d28d270564349437b8c860dea038c6a100e12bce26185130856007428a84a495db17342e380110a5d101e105840692d71c3ca654931830658e219ec3ab06791dae11c876a8fcf07fc3f3477dab1e1df23f5c0110fd5245e7ec9121209223dc898483988c243523f2cd7b1c3d1c7e2e78011101a1d3c2bb462daba6387a242c0f903bd120e0508c830046111e0c1862c858b0d749ff413792624002045c63b026d01de41c839d07462a12009c4850026056c045956100ee25ac0088073002e0b142e485cf052226849f0834921aa4fd40468da6858b004c0ad807712d618844999411069215ac0b6875684cf44d42239138848f091c6694077890a01dc310808b03fe01cc009801d026255840ad81f108060eac4bd80c9026a0b642c8874f113e13ac478891c821f043c7bc93d51ee5043e0879149088245ba087c43f087a4542085c267052901de0ff80130756022cab080c70182057c03b84832b0a03b4a9e871f272901de009808b2ac203040ff80c702be173c2e489a10756042c9ff807726e1042e04580132ac234a406081ff018e057c2e785c913420cc408780730216005c2c587e4821f0eac30d8615058a2892085c013066207c40459561018207fc063896b0192173c2e489a10ba201cc35d801705b20b54b2b87e51a921d3c2bb810b2d2e295c1f5896280ef07fc087810b00a601dc0ef483995620e6c5f1452798be039caf342a9ab1e20e203bc1310ec5004e03b859700ee004cac4407780ee022c2e8852705520162367caf31629149e0458ca90d9e01dc57684030f86031c06080c90ba21c6c48b8013090a162c9fd840d07ee227c9b0959b0bde574caf985270a5e008c03884e322552bb6045848515d932a683a840d0d9f022c3678077890a004c6da80768c5b004431683828a4f149c587cfa1123925866a081de916b04c40ef464fa426408c257925285b736f42208ca881072bf45878b0715aa22d45884077a59a36a4041807701160a4424286bb12c101de045917902220a4435d801106fe0e0c09880770ec5020e83a808b053a12146d4808b0526099400886bb1aa20e04afe808b0b9e4f1c03b808300460b6c406874f0c9d36a6046808b2ac2032400987b714ae13ac89e4a579b52295a578caf106a22c0a54ad289052520be54a882f07362ef254ac82f15290aa624282a89b530e8c1c58b0494af4adc52b4961a9260e0a398cc29071a2ffa047c099198d004e009808f2b8918b613389610701023e3988013011e12140f8862d0116173c0638597049a4a0ca504cfb879626aa669d23d242610dc7d34ccd8a4616c4620ccdf0e052b0671b925526a91cc683a808f811e004e045801300220d8c24288948d9f17449664171815209d2009cac10116004c07d84852ac202340b890690b16262c064873106c6100c27582e71826310414a92891faa3c443674c418b92185c3098da898273bf4869823120ad2b0600881f102da18b41a5808b01f61214ab093fd02e2315c96686bb00e60324a4d8d2901d657d4273938d04460d8c28e8ee305ce127c3318c1291cb04bc47248bb9f362d1a3cdcd931caa02623a9c70b2c22140a123c247263a3102367c3271e3d022e242808b011a24449fe4655873a2b2a045c485011507be38d820b012e07ec669408b8116082c04b81f103de1954121824506be4e54a4986210d7603ac4a796af119d19560458cfb0116188439886cf0eb907be105809700a6524c483408b890a022c367859701161b3c1a58655002607ba367c08d131607c462b95610d9e1c6c31086bb29363482367d5851fe218b49fb93d683df2b2432a80130af241a45628abd03d611a4ad98ac08117121404585970d9e19540098acb1592004c32a8ab7158a2174560408b83de022c12641ef8d9e19540098ab706c619540098acb0c4216dc35d937b2ac202340578d5703de524c56281eb0706371a367c65500260d741b08ab9159619540098ac906962b140f59391157d19b66668b48872f1c6c34f85310d9e0c4499d83938316138a0f7c655002607bc3168abd11764dec08c959b0c421aecafe811d018a355c69483490f0e0afc33681351576330c1c98ac30ea61e6c96b436f872e0dba6e3cacb148a2aec3868bc09b8b2af456284690f2536ee2c1945f0d19368e17781f1120e242c11346558caa368c2428db598ca4ff232acda3045a195467dc56b0e611d5e105809703e2524c67d473183e21214afc93fc8cab19541d5815b03e2558446a808d090a524c6d1858b18ae05c431687310df21bcc2f795d3069255e426e81ff0e9e0b642018d8509c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x428405a8a4a91d727e405b8a66847325a411c88ea9ec311fc99e4f11948a2b2c7888ac495630e841cf8ab09b77004c8b2949103ba459475e8013002209447b085c90b9e36ec2a28afb14962bd4850916788ee3c4287ec27703ba43f28b2c91103ba094475e8dbb0c424a5ca7493ff22c3004c233847f21e536ee0ee8ebd1ec209dc6dd51578c42077620481dc90b7216c14583511765431e145835117612fde12f92ca97bb455c439465d8b86197258acac906aa2ada585cb6f06a22d2a44ac7090d95216e1a6835517ed1fae38d87eb0c4509fe7b5913901fe3bca0eec24910b609fc44a805903b9225600893ff0cf2159c406893283bb09fc13b81dc8a8b26849ff41dd813641248908ef1218e0774346427f8a8a216c1248011021e151c8d980591c3e09fc9ff45458026034c0f6885b04924cfcaa480592092448477890c722c2151440886130c2e2f7476f485b8022216c44a8b0b22c1216e691885b021e185c2c58b150635216e691801301a624248b086130a8e185c18d88d119be239c42d88bca2c3092404d891100260fdc6ae90d1224e45548b790531fc63be402595ec98ef0ea45bd8c76a2bf003c17151578196030c8a5c6ff267d438686890f291f3029447c500da01a41ec8eb814d23e1222e340853511152c5630988d115da4382586cb1513c2586c58651478e9e188a892c45303bd195687d8655156d442e4f5838d13b944163c98ac4a207299c4e2847114c1440677c905322da24048a450fd953236ee3018dba92772a6412880130c06448477890c7225a3da48918537004e49d43b5829f086e02e449d4dbba242431c89690490b7a15746dd489b93ca27ac44d89dc86df27944e189eb06de2772861d29d13c93b664f296a713d53a5e4e183a313d533b6a8f8ced0ea909fe2d389a0846b3a5c45f827f046907d63c989e516462b5c584871303ea1a5a11aced9048208d486150fb87420e645774f83817202f414689cc9eff3dfc7c1847f251124ee5648ab5158a275449d8abc884b3054705842489b313ac26c50f999e62c4249dc711127543de0e78060a1eb4cd42c150f395ea292c85081eb016e2b4e27e92792dc6536406f8ad2a1e3235406750e38c7a127a870c8d119a143762fa8856a1a3573cb2889e4a19f11c45e74e67a81e08123c0c7811ccd3a267448ac6939702f405c89caa18b101c6cc4ca7994e447a860c12d05c142fe64b919e963b268410f93fe8a1f2b5c584850f16394286b0e89e8a13b3a6c7c3823f1e9d423675f8eff1de9421623180f527e942068298ef90476449a83ad31b224d41ae463852ea0c702f405c89c29ec3004c0694239817208e474bce97048208d47b050458ad654327aec703097e19f2034c02d00d108e67c38e9b04723d7281fc12d05c906361bb818c935326a486a483990724d4a786d1c51e1a08fc8385033920e4fd2813c39926b140662f39640a0170c148255003825a0b8a710c5c11c41263e23c898ea0030c2417990669ff31f3422e4f859f0a476a7f9c8db2c460b927f8cb2308f627a27f7caa307162ffa7f0d64707723f163898c389f7f2ef41c68be28baf148c2eb46cda70a1b32444cd5b1112549a134c01104d2008c0af89309f670c2cb0c492b925641ea60dc47918352a4e54983a307163012119cfc52119015629c82330aba01521e2c8e70789109e0c484269f5b299c0ba8b529f4b11d42358bc89f471e4c5b04f9f8a864992747c7211d1d3e569249109247a04ac8cd4743825a1d0a7c6c9e103222c427c2cf97032a4052166c2cd23553de636186bd137d3dc6af4871d11cd07160e681c49e8b3d1489648898a2a22227b6c18909b93d961848c3e9ec73b147a5c79316213d1e89c830920a539fe73f8fb896bf11a45af48b5804604b609688b49e8b181c8974f2f9fb644cc8a1874b221d3c9e94e8ae89e3b1e4c5744f199a72148c8c944d189a22392788c3a305193c3eafd863b1a1b04c40968d0d05bd16be2d7842a9c530c247144f09a29a45f42208f749e0f4a241e34e2985ee443a1e3ce29078d3bb68258ee9992e44ca76fd0491fb20bdc8864eddab4a23422d7c5ab0b5d3b6e4ec8aeb08f62ba2759ceb328a53b165888b1308f627826f9c2771be53b0e6798bce9d67130c7f24ead89861282681cd0308ee11d44f34e859fc60bdc8894e7f861a41725e5cbdf08d22f2a4a2c9451fc521e643c90589ce33f9425186ec88df2f145e7846f17a1313662695e88bfb4524829917111ee3f8a159c5fd269e0aca737d4eb0525324e649904a9cd7117c22e94c1038e0754adf4e699fc60c3c8b848799fd20c3c8c146ed8dda21e2732ce691cd639947bc4e6b887e10c47b84e699ee6457421c916e9ccb10cc8b249bf875626fa730d1f31f4e06548114e559e9a413421b90509ca30b24b474e3f8b6609d47008cf49c5338a4a348f789c5310d47144e3dad72530271dc70f279538b6205810e9c5310e47b64d2f86ee34bc1724dc984c63722713c94126561b4a70dce3729824a22707c17f02e1380e67a8e011c6d37de8a18fdb095e44ca6f9c27104b522ce28e88b295ff0e3457f4b17a2623f64257912095fb2bf41c68b169bd73f3486584ab21a137a68908fd9095644a2554c2930b520f12549ca93071a2aa26f0d3072199175e28a85d696170c6c2c4d6150625125e9d78b0b275e) (ReplayFast.packedGroup 6 0x1e3c0aa839b051659145d84ec1815e0264a9d8dd72b9208ac28e8573193619a499c88e10dda17ac5784bed869643f41b1846706621fc69b7856e8d331b0c76e86688adf1e4c417432b841602bc04c88d50ba600441a5894126a6103c2338487018e1dec07586f30ade1dcc760869306be1d8c3f88699088e04bc32486c9105e2efc38a94a50ff220d4195828b094e06d44138bec86570cac9b68a8d85e20c247fa432b954e0cac5464ec18ba600443bd87730bc216dc1b19107105e3b045df51df928239d424351dd852600448ee80c1018e1bfc2e585d304ee0d2c83491df049a5a5c1b180d713420d2466a8d9710fa3d2a8efd1dd20d209dc9a991daa1c31b3c75782a304653bae8708eeaa3b7412c779802b23b547768ee829298f3412c89f8ef3226a31e46b051dd9bae54ec2e98011015e09dc04c816502d62354011802523ba477a8f0c24d06be55128efd04b227244cc7ed88f72286263c66a8e28a3bb0fc48edd04b227e3bcca7f9134a3b32504243899b2271475e1c38a4ca3ab40d46f151d1849a0d7c4a751cb934222028e4cc972299471e22f845d01ea4c228e2c35f119d46beaa2840e890b241c19b8484945736f48d746998d3256846a284e29337266c51551af8e56147409951ad87964c147bf85ea8c8f12e43848646a3530d6caa251a3842a09328cec4870bfa33cc515519ba93a121a8abd157105d465e9ec916aa32b073c0e381a6a327414c8b6823f1df1463e1d99292a2f3415c8bd823f1df945963c39414a027029c6bd500985e63f0a61dd0d50446402402b84649837404c64b8fc29457306c514846b1455202e2f3880a90e328fc23c8c3a81e303c44385161a6de4cbc0c18144a2af11d45df5125a426325c854510785ae4dba87ed35d19f943d609688daa1e719cc708488191020d8a870d1f9201e12ac8ed5035a06a388a69fc49f267234fca6a5031880e12e2814c4cb22493efe2758cd728f9391643e8d970dd92c1e58389e11c8a2c4a7d9ca1317a211e4788487d9f9e1b3c7578233009221f27d4cfcf0d9e3abcb4382328d571b0432086aa8aef12e43e685769f4f20447e74f97918e4de2788ca1316fa2f440f38f109f1f334c7758309192e40527c1c28b1502284c5be8e3b17a13cae8eb8c9720f53c1634e9389252a13540af818902f235ea550c6330a8614e49144a9395263baa54ec017196105565388aa5153a05545504eeb9ad241fc64b91da82573ce47828f171dd604ac7954c09a32a441c90d812b241930161ce838718092ffe7df839d070e3022551caa3070e519c5ff4aff95fe2c927bfce0b1c660dfc1be864128653d7e901900e9e23179c77b4ebd8afe182a72dcb111cb62c4a4b5c57f12d52a8e1cd8aa29cf730945cb8c2302aa304272dc4750f2536ee48685ea9b2f38cc70592c69a1b0894541837b080d2fde76d8aeb15d2276456685e72da12f0605b8102969f38cc66792c6962b12fc25c47bf8b4e1efa57dcd0d05c12436486952892c3169c229896095e32df45408bd1179e20f4509492b9c66365c252430d861a24aa4c7c98f1f510c367d990ad061a3f0a54cce9504823d62548cce71629292e16489bb0de20dfa49dc20b012e06940d1890711d306940d188e8915f08ec12090b491572b841c58a488d9f40c490e90290952405a32cc5b106f222bc46d41dd8d4a137205ac011016a2f740ee45378cb2396c14541dd83ba004429b86cf115617342e3854515f602d429b88ab03da244469181dd1d7a093c9a684df0d92236473d90f8915702d40f695490d9e077457d81dd016a14dc38d824f1d7a348c0f6891125d243e446c8de88d9f14dc05a934d1f2614dc0ee89768a6f02d49a686cf0a6e02d469181ed122255240ee92bb1a22268c1288fe5046914de69180b503da2444367818f03ba4aec89691211fb214dc29489a322511b3e0ee82510d9e21cc05a46cf816a07b448895490d9e1e0402c84e122ae11fc45f92972a16596a367c91122ae119c0ee801315324a5c897912108fe10d40fa42399522292a11ac8ab0d9d02d600880b5127617342e385450472077457d8af10026004405a893b0b9a171c2a285d1047236ec0ee82510f02378c5a7846708fe1854944966f046a43ca5a7c71b00221aecada8c8695e3004405a893b0b9a171c2a2823903ba2bc457dc25100b12bc60ee8251016a1c6c0ee8af108fe4c7a578c0b5127617442718239002600442e685c70a8a1e046dd81dd117e5a0ca1e823521c122fe70591c7251222fa49dc1dd04a2077405a823912ee0164a7493fe917f062c70082cf0d5108e60ee825104711dae024855d21e908e605a8dbb047246cc3b585d100263da423f90631b891dae6dd91b307e21dac7bf82988ed7077405a871b0c3e17cc6dd893a8473077454c40b5816a07741288013002222fc11c8b4f0ed616dc2e485cf0a8a428457d8af514961c2c0f580b717822bc45fb91608ed72d3c11c88bf03ba09446dd80130c0653a49ff90a1149602dc2758f971ebe3ec475191610a6e0a7c3b54b4fa1fa02d211cc8bf03ba09446dd80132bfa4ffc8d990a115ea292c23b80b709d63e9a05ac1dd1b76004c05a8467117e094478882391f0613ac7ba48bf83ba3af205ac1dd04a236ec00995fd23664ffc3c08239117e13ac05a8f8e95230d5c1a78a9095632ac45a740b58f02)) (q (ReplayFast.packedGroup 6 0x317c2b9933b11c2241443a85eb02aa3e1464b8cd286570a447fb41db88c2266a089c3cf081e0f9408980750b5215b4300845703b5044e195807507ca0abcb4b824d0bfe125c08985a904ee57a42fe43e5822601d414883e508a238dc67a8fbf10e90f961e7811300ea098422883ad081e371c67a928924be0f9407b845312f21c7422a870288a7497c1d682150e3a11547ae43cf80ea114472c848719ea114c1e7832b80ea1144a9b81130b5257a4056952704ee097c92f832b1bf2121c222846706960c6463c879317fd0cae03a8451090e114c2d482910655115626988de88a3044c03a82911f7e378a211d04d229e08fc77a430b95d62764a568acc8227044c20780750b520a440fe84231cb24a2422c83e50615108e089807503b70a4470f411380ea16a414881fd090e044c0ed8e5919ea108c229832b06c605940b588df008240a4267818b12c23c1410e8c5e865733d472c81fd049a0cac1e7ce370316237a195c2170617237c0208d4083b7044c03a829103b6544c6f141db890e119c1f8811303b61154369844500ea0a4413b85b7079e31e4195969717ee35441858e54865717ec61d833106550f3e03a8467090e0fc408981db0ba607f43e684550bf61b4c12687010de61bac1958d7105ae0ddc0b58a2686571c0437c85d303fa191c0b2816b11be56fc0c5964e83b71b4c2e98075052209dc23281cf03b6029407a8c5f0d3e0e0466a832b06c601043f3432b8d3e0e042db834b045a093448291d10d8e353c2f58f8e8227121c2e98075052207f40898bb10cbe2fa43e6812b23360f3c2118cf48227121c03a85a9022633d4211845306560f3e72c8e371c7e0ddc46f432b87e211442438cf508a63964222846704ee0d2ca03816502d621bc18c9029094617ac63c82cd8f263fba089c3f1090e174c2d4829106961b4c1b081132d2e3d8c095919b0bf60c64abc8fe4825707f40e780a518be4cec167804101e1044e1f884870da60d7461d40838416025c0fe82ad042e098445a40758526020c16680c900ea0934b4b834b09d60f2468f85eb1ebe3dfc52b407581060a4c16680c9018e0cac1e785b507e20434089807502560d8411240758416025c6e385b506961dec42c86f30632208c3a1805b00ea13ac6dd84c5a2f20f22166c08304ee0b342629697049a340c68f85fc898b0a4c1669697049a020c195827707e2121c2228c791a3e00441a58319098a15de5ab90f8898b0b2419982cb14ae05e41f3c0c30196008a166c08306560a4c16683cf881e15d409984c4859b082c04b85b5090e250438e812b1a3e08ac18c8015002e015ca9d88891fe6466c3798c148257082c04b83391ee2208a041c32b0526004405785d30b9621f412696970aee39d400c80990106103c09586bd0d86197c7bc8f5c82570a4c195887d049a5a5c2bb8e750106103c07d827706960c64095890d1f52396a095c011059a0b2c25c83e70ec5020e057809901f60b9c008827707e2120408681131a522c5418c936f23561b2435e8d3f29aa3bac0958c0900de020c39a936d079e553a58ac0c7018204b468287628aef0a4c43e9697049a0cac00880af04ee340c6868577081e02642fe86bd0d86197c58a45778196030cb4b824d00220d2c1f884870aee3d8c5ab86c90dfe05e442496bc9a1b0a4c43e824d2d2e340c1958011015e09dca9d8d0d081e02646e985fd0d7a1b0c6904dd384ee0f8c25c865f0bf934361498dd710fa0934b4b832b06960fc424385771ec62d5c364865f26724ec25abc319121a3f922bbc5cb0ba6004416689a10aed21f62e9832b0526004413b820b012e2ec443e80fb1ba61314207810d02260c64411812d0ec6010c48690e106c2082c04b834b1a1a1b1c8bc8e5a90fb0a4c008832b176221f406180cb06322d5c207857500be12e4169802296af519c0088bb1090e25045ab4bb18d7a1b0c32f903096af0c6441195291aa654f41b08c3a90fb0cac149801104ee0d2ca9d887d081e15d426284b91282197c8ce487d890e25043f8d56d06ba088a262d1a921a90cae149832b019209dc2db84c50fe216d46269697049a0d2c43e90f91c8a2fda43ec941056a477c079938c8fe3131413b85d30b960044126969706960d8c4d088811cb633546cb887c898b0a4c19580c9176216dc2da8dc7189a1c7426287f1081d1316243894116ae121c4a0846703da082c04b834b0dda353c78881a309c23f9448384c523a2089a5d8c2930656032413b85d3176135c61988d709a9f514c7884bb19762103c2ba87f180be1fc25d8d4670b6e0d2c1f8848712822ec4364866919aa18e48ed8fe717da4ec47d94bed85e638a48234bb183da082c04b85b706962ec41af8d710dda3ecca2981a30d821b1c5134bb18416025c2db834b06c60cc43768fb328a6068c36086c721890cae1958bb1049a5a5c1a584eb189a0f248d68f5e976309dc149832b02d6313427591ad09d6082c04b8dc70b6a2ec48349353081e04344d18eea976354ec8ec822b06be089a3f8cdbd026655c2195d1dd0b96174c195824d2d2e0594008836313420d246cb8cd51fca293c1cd8ae48657082c14980af013205ac0b291dd0ba6004413b85b706960cac5f6835f2a8a103c2338ec101f641a408686990fe20afc486812d21820b749c287632b4a382c6a780430e0a438473d84fb0ff2) (q (ReplayFast.packedGroup 6 0x134e03a854f250600f4195835d0886004413b84d32d2e1ca45f48d030f7a121c5a7856289a701d42a7928306ba0eac005949b069625e419886ed131e0a4c2d482af0baa23840d790e50f262a12195c0750a9e526c737844306c601d42a79283007a003c006800b293609dc18c832b0fe2134cb4b933907fa340c2b1432b8a9e09dc19592830016003c18c82e50a3a08a45f4803d2d2e54a41fe90d10ac5110e03a854f250600f4007800b049a082c221836106be22d45fa96170baa16d46e385a50b5208ac99c9293198624362708524916b153c941800f293607b49c982dd012e09dc32d91950dda23644c783fd0ac51f1ea5a8c5e888701d42a7949b06960d841af8e6f0a9e4a0c01e824d0416025c007800b0b6e110cae4822b0a3a15cc170933911c21bb44418f828887153c941803d088609321efd23d2152442492983df2045110e1fe820b0a9e4a0c01e800f29360f342db829304be0b74376828b07d6263c389844323ea09fc8f1907b033a3c4a221c82f104e13ec3fc87f70f1e1f1ca6b844314f602dc5084827904e2eea450cefd01fe3dd2441d1731fce12b48bf487d855a088a438c54310211e2610b878884cf099c63c48499ed610f489947bda3960d8a3bdcc9b0a3a32c2319caa10c66425429a909080eb05b403a474390e211d423b8a428c9f03c42314647931e17f2322c4ab20a918067f191690ad312ac8a445679f722fb4825452787520b720eec18903b911be8a78fe923060bec88c43f3848e33d4149417987521a1452b4155a0ba43641188f0282572b545898a4f13c2179c23c81e11ded01d60aa8075025602bc38e8cc506be02640bc43c5a392415a15ec88305bd061e71b8e6a82f3371c66f83c482ab01d40958aa8826b1af462d412b826a04ac07d80750a8e09dc0aa934126f215942b4840913161ef40bc86bd0d86316a0bccc1301ae4bfc87641558d8e1b04095813500ea10244c58f96826b04ac03a824502aa04d434a8291265e0734a4981830ec60fccaf9415582560554b8180c90a4d055603a82450256172c13b85b70b1e04d41488e75002212e40bc840907ee524cacd898b2be61d8c68b82bd0c02257c1168361030e055473d912508de513c60f41879ebe17ac5df86450dda3e94327417980ea163c09a80110972151c38482450256031c060840907ee566caf984e320d2351209ac07512fe04ae09a812b0d3e3054148947e826b01d409a93790ace22cc2a3856507ee1024095801102f2061c3238d290a2d191e7fc84630bee25ba0c3c0af013223820bcc075026a102413b877b052504d609580750a8e09dc1a58245081204d405782910186032c0c3836102d6059404c817913361a642fe4179802205e442481ab0d92137c6ad96590bfa263c37692c71fca33cc5514187825604d414880750812091413b8941056a266c0e781c703561b242fe413580ea102412282930e86387a095c135025601d42a3856507521a7c9bc88c70d86159c470856904ee0d2c43e9197233a0a44a2b8462826b21f403a8245045a04ac34f80110b96151c13b858f097204d4323829122c24cbc1bf8e0b039e061cabc8d5b07ee117c271899b0bd64492323c0750a8e004409582450b1e1a7c223887d04ee0d2c149826507ee05948cb80410d92008c8ce80f500c104d64d082d729cd04ae3238075025604d2444cd930d0a325c68941358022172c2a3857906964d049bc856511660d8c2b38f790756228444088e1003a375c09a8c5f0bd62fa4583848713363eaa095c6470022172c03a854704ee04ac1d589a1268215947bc88e1081217f46098d028257191c03a812b015e375c2a393790aca22cc2b382e5063202644aa487d881201d2095c64700ea09dc149812b0ef74d049bc87430ad239ac4cd85fd0d92091a095c48707e60a4c2a393410aca1d0c5f4812b08c91d0e7cc8e368c8f0d7c03a877b05ce00442c784b9045a09dc3a18dd705ba1bb436486390812191c8ab913c8e8701d412282930e86119c4cd8be91c6e0fdc735474380ea1dec3a180110b1e12e4116854704ee10241868cd50c72191e3238e8526d91d0e14982e7048a172c36484e310fa266c5f48743259e1bb243ec29305ce091418686ed090e4b3c5f487428ef701d41b0898f0022163c25c8245045a09dc43e82910ef61b2431c888923be449481196c1242522269d88af08ef7263c3bd487d86c201d44c78245052621f48b5848717d238dc6f1487d80ea0d844c782770d921dee20485fc8e8738dc0b884b68cef5a5c19886ec8bf7276450b896b0bf5191e60d90011e5517ee4e494f9142915b6577955522fd134e1688c5e892f22a427d445985162dfc5428bdf1c76285222bc83d15b5115697d82ba88a708fc75582f71ddd11467b59133086e44da1f2ceff2095020e148804101050cae33b94588227250467a86d2814b00b401b8ea880eb09dc1a58075052216a408980fb168e3974956832b282a242c05280ed18be51f41f295e90b6a58a46d196971f7e0f2438e887521c63ea21f2c0750522044c72e92ad121650540528c5f01d20cac0fe933b008245943f382cf06c50f3e9448de286570cac03a824d0522044c9568e5d168e16d40f8890b23890cae03a8113049a0a4408c84811ce60cac94485d3045a39745a382770b6e0d8434c941502d60d7ca3e80a5119e) (ReplayFast.packedGroup 6 0x23ec22e8c5f143233d2099c083012204ac2cb840f04a60d7c132829112d604cc44c42658256165c048808304a60d2c0eecfbf1a0a514c1e54083825611fc30a861b08ce02442cb83fd19ba0d2c1af816b03ba020c0578dd7013224a424e408389d60d2c126829325121e6c24e80831ae224a4132954317e5127627586ed19f63d7c2f593051c02438a0eec16502d60d7c2e485b721de10a468280af013209340ee81ab039e05fc0c088d911da17ac376894a83bb032c14885cf0022335c270893b120e08648c7880d093a0772682cfbf035d33760958cd3812256b22b6c56d05150dbe1b78a5704fd1d2e3a5917e999b3f944a3894b92962f3a4c4c2ad131133168e18e6104711e2e3c5831a991b3c346468f35047a3b32646c241047642aa643c8af1e7e08f47684afd95fa3e32640c40f21aa02d2570cae1071a2bba63cd00f20fe0bdc8c84c5b8e6e001c03647e1a4623ccc85487e1249d252e5ea864d177124fe1d5894a84f3171c49f400384f2000a5d8c1fb176110969448424987702a46974c1f8022376a5acc39916b12bd607a944090fb015c43e46ab8b4a1aaa144cc81051119ae0e7866a8e53004439442b18b5a0ac24c9c1fd132519d638a8674890707f4241497183f625c2544c6e9151125960fd89648eaf0bbc3ab49758b5a33324a5c71b191924fe0fd894a83ff07fc49f486783fe25d234ac69510cd000e1788002934f40f457a46a983161aa24cacc870c41175e2eb93ab0e3a26522eaca81073e26aa20dc41b0baa269a583c54715e3163c29749b3936630524b5c58f081e15d4126474ba29a3f9c3a59116913346bc1264659881e1cbcb4b45fb833a3c5a2eac47b113115be3c98b3287230e4455d445987360e64533412b8baa1164095856f1bc20c6c18c816d094617ec2a7949b1b02135c59f85628bf70d2c2078fe525f25a5c7b145d5890e0fc420583fd08b204ac2b78de10a120c6c18c834b06ba05ac2518fe51cb61a14b4b8225045225047138377120d15beb7b812a8a3f299c53486b51389114626b9104872b02dc4fb4333822638047134301841e034ca3382e4851f1964381427b8f26309a098ca49156e0e54570412b88b204c46f0851f0b6e04ac13d42858d9e08cc11f8eae84f7263c14580d30e2609ec78e85fb07f60a1405c8dd502da3d3411f8e98850b2bc44b5427b95223754340905d22860a147bd412b8dda251c18085d5094605ac0b68de1114e176c2db836306622fa4b4b8333110604aa098c4590a3e04c44c78b0706960fec069828f0a9e0ff46c0827a851f11644538b070a3e04c41a5898f045a034c2db828f1fca514c251849f18a638042b78450983708cc7d38eae960f024422c851f01a628444b0825325be387a098c94702d60d7c45385db0dda17545dd882b026254745838b4f81ee237a583c5a9287a556c860959c90570b8416f8131265d175624385d4851f034c5408b3d14262f444e581e10e2e0e7c1478c891f150cce19a83330756138c36388e110562c1c6cb8e0b05c6400c00e8131096e116c2144b159f3209c2583c3ab0562520480142b18562556a28fc459162a083c45385db2936147c6f08b07169d2f6e0b0808712992d3ea5a818f1e5e2d3c5a84b07815e176c0f6949b0132228c10788a705c20b8c0ad94670d3e05fc471894d1aae06ac07b80870d8e2c1a323c1ed0dda251c17082e306660cd4a33817f11c6355c0d582b111c1147e0f680911776263c60482e1296a4ce46a981578c8e306c28f8793177a2f6c5eb81571765147e145885b06a2147c5d74c1ba18e3b0a604c35f2a912eee376894706be0b825a7d4531fca137c2524b3f967e11d423b89fa967f27e423c8b6c962b11640f688a7232a0714a3e947711c605f417192a1162a1bb426b8b3785162adc27b8b42962b46540e288e328fa05f495081ed28ee229c17185db0cb60244439835f16292c7628d867c962b1bb426b864796722cfc59e8b4102ae2cda22cc30b06361162154d4a7043a1be41544459861611644a3898f0c8d2c1e2438d208c8f00445ee84050c8d2bc61fe9126955343bcb584aa383da2f748779477010e01ec0114aa1928e263a323c2771545116618589470c8e1164662830b06360a2c527c4eb19b91166185831b0c8e16dc52789470516116427b8bf6949f0c2c18d8647128e174c18582770022263c5278aa1080a2a8e20585fc949f174c2e58f1d15d201641468a4f18da0b5c4554aa18f6e4d7404d4a4f8b96174c58e84b8948742fc8364a1188061014129496f86060bf418290108c8f0244185896f04ee094c2048403128e191a4d6c4871336449a4b7c30b0635086e2c7821b049d0c061808fed05fe450a180c301201525ae88f91311ed23f6489084af1d21258620594c892ab04b416e44438802110a45acea10eda3cc2438c00f2c6920ae1d5833511cd1f1e83d8f1323ee21c486f442d885a45a22eac99b06190c2e03a8403061516d639786d318750f2e1e5827f1359110e1ff824c84870914121835f08c2478422144d388c243548e3444388ba117c02b95c886573dd48bd90571dfa20ac8ac430b80ea153c941803d08860cac1ae84d30b6a5a5c681807529360d2c149825506160ff418645b580ea153c941835d0756003c006800b293625e41138331261214742da86ed11c24ce43e3888315e1)))) (q (q (ReplayFast.packedGroup 6 0x17342e3871b00220eac4d089bf130a1a7416843bd8e360c646638aed0ae6101c1479385002e0ae21d6cab515762af43e58ac283eb01f40fa85da85d732246e78fb883eb102c204846700fa11fc30a8fbf03ea59bc6f141f586960bac0fa84111bc50bae3ae9697044e00546bd8de284ff0ef41df9204811f45b4829823d224d020e2368477179101f613b80110106153404786c90ba201f41d6827f05d60fcc33486390c76257c2ff90350122121c4cd824923120abc7ca91f285d70044041808f04fe153403e82eb075a1744200866900b2257c2ff89ac88030044041808f04fe153403e82eb0ba21b245d8865f17d2307c39584871336073c14896bd198909fe03e83ad0106023c2e886c90a9a10041b0866912be17fc13f44018022020c047807d085e10041b1442f8b96174403a854d1ef226840ad8cd52ae60ea2200c083011e174403e86c917622fa413fc487026b266c8b5407d8022020c047813505d61b0c35e85cb0ba21b242a6827f012201f412483f3160e163c105822b012e1a64200840915e9100600a863b1c06356c14986372a750bae36186bd0b96153463685450c7640c213fc08f0ba204d404186c30d7a1b242a685b7085e0bac173827f2936100c1fe840507d60caa175c0590cd2412488f863b116644347c482f117ed09fe04780830d861af436480110cbe12e413f8db1118d09fe04780830d861af421785d1026a1b2413b8f891a060bac173840b0626128c13f42eb85ce415c8a690d31dfa16f44084135811e174403a80830a9a04d41b0835f19aa19a4a4d928307521474005800d1c0608ac1758c5f08864f9c34c8c21267504d604785d100ea020c2e5854d002204d41ae8cd50cd24a0c3de851d115904d62e880750d861af4364854d06c60b9c32f949b250612e4006803d05d604d425f83fd065501f6129824b00fa0ffe203822a87e7172c5d8865f160e092a1e5c3fd07d6117a1e4d05322720c247f1408f811e347c04143a9a9360a4a1bfc3ff0802094a195c32b22d50dbe20680b4811f020c33380830b12020c04783610ccd09fe30090da811f023c3338082826726fc1b1408f81060044099858b0c2e184c40688d1075a07440e4827f15524f6c057808e84ff13ac6d8413382da09fc09986bb01060c4417385c90a9a09dc008952d06de06bc64c82910186526c6ad840f1b7a5a5cb5e81cf178e43447ca900c86df1aec2708cd7198609942f9862528fa1bbc46f816501962f64078427f8266020c2a6861b0c2a0ff43318d1d011e07440bcc0af28f904ce0418311069605e470084e704fe1aec1bf8291026645e476c427f810605e41d480110c1a340440641798106153413b817906ba13aca968d0106de5a5c52b82fb04fe526c775436f8e5e08a4207800b250505e6041854d0c3618542758d1d02f23812132cfa11529020e04185d10255020e132808302da0c6a17dc9db13c227944f589e9214219cc0f58dd885a3388c6f1426794ae44f2132c083063204ac2db801104ca165c2c586190c2e100c309880d198e0b440478685015e34141b7426581060c6c1a583190256173c13b82fb06ba128c13384eb04ca0b441e4949b25060fac1fe944d001657f43f8871e879317ac262426586320c6c2db826529364a0c1fe800b10e20dbc28e8cb12d2d099e041831902560bec251831b02ca0d742e781ed1a0a526c148826708fe0f2445f84e117c9099e05780990d76103c32c8a2b04cd0f2609580830636004417d8d05293602bc04c81ed0632128c1ae834b05ce180c13b85b708ce186c30a83f10ef243d440680d90aaa0f2414283cb07e61cc48ed43f383d252ac27e43cb944228bc3268a34879318cc69b8eaf04661b3c0158c7485f755b4041426589d617ac54941dd83ba28bc2368c1083bb11a423b8a2282bb4c144b14133914245aa041c0830256173c099949b250610141f583fd0806003c7df81af02ba0d2c1b183cb03ba1bb42b688831ad2128443a930483bb57f42db83312d2e1c7c16b836e82bb251c3db856c8267020c09585c90b9e16dc0088133081a021c0b6840b00f61aec0ae8291154613ac0ee84a318da01648c5900523a60bec8da41dd926e0fca0aec16d02c605a413b8011052602bc04c90f1182a33342518c6d00b2245a099c0110256173c2e4808302ba0d8c4d083ab0b6e04cc2c586170c2622f440689b10c861a9432086ed09c20992099c0110256173c2e4808302ba05ac1b189a102ca0d2c09986bb081e0f2414881dc87930d8c1d5834b052636f451588812d2e128c13384eb0bd60f22133cc1504ce17ac57e426799ae13844608009196623a2132c5eb1295057609580b50416025c09980830b92173c008815d0b16185c1fb8613101a1de46368059236e411447d966f052232a20aec0b50b6e103c64087b70e5e36f42ba85f525f6501c245829106dd04ce041812b0b92173c00884670c36185430c847f07e204cc1b183ab134226fc6d387bd075605940b5834b0b6e12743768d0501960a449e9894b02ba06ac2f581cf09a105761d58cd7118224ec355815d076504ce0958619010600445ee84eb128e1edc5728aef14920e8c7af40838106024409585970b9e09dc099949b25060fac1298293001a003c1af8fbf04ce17cc132887e84cf34141a583cb1f7e4a2444184a10c224c1413342658526) (ReplayFast.packedGroup 6 0x41f40ce91fa834357cc0d045e9a36a17a480247918416025caa49351119d1dde6438d3a883b144420e40a9815204b41bb899c89cb221499784e48e4f02a41bb89af2005131636886ed07d23d7c26241a1ab623522034c1a1211a01a439341a18eb601a40d04727a11a3b94826453d8a7a1c9c914853b244d1c9e29987268e635a5c39791da8e4f14d4915471f861254121f4c95307d10ca682591330652322237bcfdb209644cc09e910e8ddf0d341aa8bf88cdb31ec5da406980d200b467743e987d219b2355c3070ded1a96a67912e8d332d0c1cf8a848d0b15043934219989a229c10c43ab8756243c096818c8ccb3e945e546598f262f7a001c59f00050636054818c8c8f191c55b4655840e59ac7cf464d91fa2d7c5b64647948a525c562464383be04b461d46419d0a419c804907a8baf56549e785d68c6f05f48e089990b5d18d659085bf164912164f385bf13d5110e26e90f71ed90d266bf844282bf00440af8485069108361068ac48c5b0e241d08b048c23034c087460d9e0e096a2e7c1e915a5172678382988b4710d481045898b7a413429c914e8aef49c482c4575a0b232248a7456da2a6322482e4153a2da054c8aa41138d9204aa02ec113012201722a2c0d3034a2532262c4c516790bc61788fd688e3153423844d1842a2fa2175c6ed05d513165ea83a113550fa61cf8a8a8433142433e8c4480bb13442a6805d043201f4238405d8022044c26884c50cbe01744b587d10d92145a02ec4c509a20864089835b0cbe1b2435e86c30a9a01f400885450b52169c243894107d201740d788a3129e55da2a2cb070a5e101c12644d1843204aa262c21905a112e6328961a84873f6c714904a8433044c2cb82190c2a103c126805f2b5108660898597049a12e4089859704861c6c312846709a20d2c10581ef012e09e429386ed098a1de4476801715da1a7c10c894e8a4f514c267c793179d12e608985970486134425c824c898b149c49444b98e361b04a89834b0416101c04b8aed0c7a1de437684b888872cec5968b410f962ce21f4c0d31bc5090e03e875d0226165c22186ef0c36103c2a2824d00be0fa426291e104862f843df84cf29c51516089807d081e1bbc3ae8cd7098b093402f83e9169e47821e1c3c32299110e08985970886103c31285f523c1110e1f8861500fa044c43f92bb0eba165c301822d06961344a51824d0416025c1af84c50cfa1c0c2218de301a6083c0c78c9b0e95110e2708d6b057a3f942218ec289a30d8408944c5acde169ca9f842885d70bac8268fdd181e4442175cc8905d641721e1cc8920ad07de1e18c891d7e41647dc904f20a24154821802d1082012c09481f70eed12864549546888718cc5f78c0d0eb606843d88d46885f39c46798ae8867733cc5a1426999e628520b3cbc5219e284a089c443085e1b24089833b02cd044e19d807d1bc2044c20784430a9a0cec66a8165085e01f400884a10cd20d8c134863506911286364865f0a121f4428b4471914e19a2221c33b025510be168833b8226004419d854d085e1be42fa86130e9e18ec0b6840f088643544404443867610bc03e85a30a9a00443f685dc885f0cec089807d0022110c217854d25761992221c33b0226110c38d865f0c4a162c5764443867601f4200c54d07e74aec331433b82da01f4089833b0be6184c20783f32b510cee200833b02260044217c71b0c4a162c49f8362880305b4200858b0c260cec008893f0b9a1c6c03e84a088030cec38d811308010fce00a88a30c590cee0b6833a86cf29fc542847113910cee1b383f70b16110c089807d00220d8c1f9833b085d0fce1d586130c2e151c1a5833107e61bb4297863d09733f9476143678886044c03e840f2bfa0d8c13496971102195425190c920963bcc8998fe506cd09a619890d500be20e46de89a904d23804a9e8040888701f422185470b16185c309835d0943004418c84a3094254747f28d8d19962222250ccc70cfa25ca24ec9f313f227fc0db89fc88ab2ae45228acb0fae2b22221c11306ba103c397807d0eba10043758455085e0d741a58d051aae19642bb442f81a613ac8cb4401881e01f431285f32b52005445187e486770eac309861700fa31a42d485a711ce4b2c22e833b1c3e145c45188e887e7082c04b85a911ce0ce482243bd813a03e21d2cfb11d4608fc7ab416780fa229c03e80110a12059c1de438fa53a2d0a0b3c167015e02645ed42d180fa176a0fac3a5071e2932089c3f1081610241a5807d03ea02bc069820f11460b442ed8509114e121c99c80991aa6044c11396971cb63f942a68c450cd20d7433e42d183ea11fc69486150c3601f410780d3015e102c2048467069600440b5809916f60fcc16886490d9209e4b4b93b116190b462e685c7015e02645bd834b05a20d8c49f89a10a3a231447086470bd62d444d542d18c662dec1a582e706ba331c18c82d1270a101cb4b8c1b21f10fce2db92bb0eba10041f9854d1a390fce1a582d107e510060bf8c770f210fce5bd88d70dda252c14286551e4d0b461ae83190cfa236c4b68be483eb0b440fa807d114e1424008812b0d920ef63e88de285a307d4205840908ce11fc30a807d077a0b441b143bd869601f416883bd0d921af432f8d3f23a90ef618c84a31fca43e47d186852d2e135c33583bc85a3)) (q (ReplayFast.packedGroup 6 0x354b4b83310dda0a2c237857f0cb101a6046806927fa244404680a900d20464009807100ea0a441d4407183e202a40349199031201c40398081a5120a52039c0a9011a08b413b80fb079a0c9c7ea806f107e1a32038c18906c20d7c1a580a9011a01a4a4981f12412046462b80812332004c27184eb0d3a004403982810af209142ca858f052a111c9448483096e01c44ba84a30cd21c14376866505161f1c413882f177e19c427d82afa6ca1a9a140c3cd011a07c462b93fd23324e3428d962703170f3448e418986c202a403481f12332004c0c4840303160a54944921312c6405484783090cc9062e03481890b2a0fdc122840306c20d7c05493fd01ce02340f8811901024664116801309c6004414a8073251201c415e86690eb61a8c3328f1b211643a4962418986be02a404681f12412315c0408189055e4a0a0c4c08d03e2315c9fe919903074e3428d807fac4e2472034c96101520a041fe83f103e208b413b816500d203ac03f86931216062427182a280d302a400983fd081201d4046816505020f140c187631f6a010c512810d018e03041af956d03e24664116827701f654e4944864300d209d40c588d909c63f5426295ef1e3e3ce40a68eb480d307c407d85130a46268c3348bbb00ce01a20c1c165078a289408680a9018e004c1fe807506960a0423381f12332005c0c186fb025e109c27196bf27620b321e2c0a900260ff403a81f1233217221c9cfff237e12b48de4385aaba194457742b9899a138a033c633050a019c11942af92ae0932151c2af078908e677e917b0546415a054c08d015107de7f284a3062d07667ed913b095644ca0cecc4904a5064e7f28abe81ab3d2c7388f1c815302a40f89665015207dc20487b701aa41a40f88013057255243c040d588a20ff4054801303ee10243db810d08ce07c407d906907e20354173819d0326056c9b9419da25a3bc4824819d2245064e4d3937d04710356aa480591e3a07647878ede8153064c0f880a9023a03b40749209131605941a581f708a2004c06a803f070a4fd41c8c2b90c9a3eaa1c2c34b19fa5a5c15ccce52209064e0f880a91316059422880d5007e064c0f8811d01da039c0fb801319423784214891c832711440f880a91316059406a803f023a03b40749493241207dc009819306ba2a0cb4b938d01ae146c284955b003d064e22881f10152262c0b280d5007e064a0ecc42f03b1064e0fb836303e202a408e80ed01d205941a58013081e4e349a994dd083a5a5c2518fe503b102a60fb840908a204342338165069602bc0f8906907fa307404c88d5144a02a4170819306ba0ae4114851b04e6062c27191791b89064e60e86310812119c1a586470ef60fec6d484530acd02a62288165015e0ff404c8a2503e2235460e801303ee1024086819306ba0e1415c82290152146c139818b09c63f9c8bd9057222e45e41578c7e870b0b9c204858908ce0d2cb4b8f4b055e138c263818b183634ccb01965a855f514c12b93b0832711440b280af07fa026451281f111aa0fc4834801303ee1024086846701f60d8c1c28331055e138c263818b0326090c3cd8fdb226612ac37b42af86c60d2c1578257276245e47a543858812119c1a596971e963c7473882572762580c271965b031634ca170d69722090abe1a582af28a60cc4b4b81d883ef07c40fb83912cc907de22881f72a4a02bc0f8801306be0d8404c8391023a4824a4980ed0b2a0b843268385043254543338cd50a463b74aad96270d8a4c5c9e88fd51d0a055a1c2c0ed002619342fe42e183ee1144a92834b06be0d841c881f1023a48242c7859529260594057809911aa004c17082192a2a148caad965a85c3592c31880ed00260e14aad92892a16148c35482e109c60e4a1c2c0ed002611641c284e505b90e1637683850cca064c89c44598726128c478851687270abc3768664872310240fb42af8dda514c2ea41f784a605940f88451049a082c04b88d506c20d7c1a5919926a607dc07592091216119c1fe8391055e0e4c22c44c59faa2a34b5f44598152476c2628fcb07f50e4e04b80a9098a1bb422c852707264a82262c0a904ae199c54481d31fce4ec488b914d027a415a22cc6ed098a175427184c71fc90e460f8920908ce03ac1c883fb23b61e4c22c439183e2004cb2d8219114e2bec4d186ed1fca17520fbc24d03e246649a9816508a2082c04b88d506c20d7c1a5822d002619ac44c8467021a3074115851b0a3a107428492b91f422bec4d1839119c63f9437681f68cd73b5c228c1f1255a05bc08c866b081207c408a80ed01d603a4073846706961144a5c8d752d2e44141fe860c88a30464335840903e2045407580e90cee4a44111834b08ce5a5c22846778232102433584d7069607c408a80eb01d2046423386470cee5a5c20e82268cef0d2c08c846706c6191c33b83fa8cd70464204825303e204543de811908120d7c335824c8f7f555c5bb8b488f7b04644b0811908120ff41b0835f069607c408a80eb01d204642338e5d00260934115851b0a3a1074284962704b60e4416f882b09ca0fa4b5f439187221bb41c741d38d8a1afc0e9406780ce3aba351c6a3260517ee633929e83b307647a543918f7a0fa20fad1e723fe17ec83f4131826207d41c88a448f7b4dbc0c947b1a6b22ba23cdd1e51e2a) (q (ReplayFast.packedGroup 6 0x433203fca6703a601fc52e879306a229aa03fca6b003227140f4810714da512440087ab0fea4bc403f8a69200e35645228a5b06be053c52c80df0776297c525834304aa082c152414f86be08543298185138202141d94107820e29143c9835714d5041e03f8a690f260d2ca1d87fb0bbe1fe441a87190e3600644e2810714d60d4452e814f14b21eb403185970c3e07bc128414f94d6053c2bc835506a2296ca808a5c829f1c6c0838891029e29741af8215203e194c33786790cf61a2c57683550c3e296c2c981851382021444e407f843207c45358019138a07a4a5d87fb10421fd430188910a3e01fc1a5835506a2296c52e81f502b6087435b96010c16296432485b72112311c374867b1129087652f835114ba0d5452d92f10e2a13bc00c89c50af219fca808a590bce4c541b68808843329ac00c89c503d252ec40087ab200e29120f8ca6b003227140f494bb10021eac53681f11ab2296a0f8ca6d14d600644e281e929761fec41081f1148a16fc75e41f183e229745368a6b003227140f494bb0fee20b453182a114be07d61ae8019138a07a4449888f0cea0d0c10a8a5883e329b45358019138a07a4a5d87f9106a298c32881b4820f29ac08380192206299c53089c501c207a40f881f50209068677b87a90e821f3c9a48104820f111453381a114d6041c00c89c4820f29842ff8a5901be299c2508a610bfe296406f85f314d21c3c2f086f903d22994aa38ebb0ff21fd43fd94450af61f8c97885df148a4cc4083820b0092009c0368d5f0e66297439083dd282d07d638885e11bba551c3fa92f103d2178437c84392c8229a427b879306a217d45228a5d14b22f346af41f18bbe1fecaa341d394ce068623a847714d2004c4e2418d8b4e4aca03ac075053906262cf825c830758fc35b412d8a2e34a48cb411da4f2040a08cc01313d2004c4f0801313ca53a408c834b21420d54a0889d9059227740db897713d5046600994e9023227644bb82fb1376226a08cc01313ca188423394e9218650ecaa894d1070e0e6c3fa89eb13aa27744e187c90e362314a5492e90be6275c4f18d8b13bd04560158d34821b16a42f9810d2ab611fc947410d88fe118207cc6cd0631013e02780f882134464777823f208d03ee1fe805c81db3ce43b68ea281d70ce411240e99e9a3a6411f8f7681cf241c4bc40d799e62c8206ace211d1101ae0359333194903163818339129d030621d904c817f0284a4a40a98a2214544f8407f851a299a033c1c511ba0714461401f8a7614cc8c14019811a007c00c81d128fa02bc4c583fd0131007e00f808d0032019c0088861267d007e009801f00fe328400c806701923784204834b011a07c408e920918ae41a4aad93f52cb60e4203fc165003e1024046801900ce032405f81f1002616541b0835f2412524c62b9199002204246c280112a4a01fc2eb871d09c2247444284c32ba6264203fc4df25ee24743d3807e80cf557c204801f811a07c400f801910c605ba00fc0a900ce03049ca8019019203141a5801301d603b406a949b250614442898757003d035607680eb01d20d2c009840f271a4d4c28d8509003f5a5caad80d7003e0b82060c11901530ff4054810d0032032405f806703e2004c1f8816511be238c460817b030200446c295f301820b9c46c80c7a2f24ec41e140c188ce063c1a58363043a0cc419c826d0e963f9c89e8667188a49a45f683fa80ff229c284898280cf094c1af807f003207c408c92092926031444c8067250501fe24083fd00fe0594233835f06c200640f88013018208644c0810d144a23044718f0f03024bd4262815681830064233835f06c207c4054810d144a238c0c089550dda055a054c981003101fe00c80c9130101ce6798b6080e3212c4c684d680cf2b7c1264019811a00644c5801907fa023445d40198152019c00c807080cf019c1fe955e80cf0064054806700e3031c046801101822012033d55f01520064008808d00ce0304063880480d31c4c59387151645019e0338481079e0a4c054406789d6138c054808d03e23cf4240829d0526397408a90130b96039c25b827509464cea00cc01907fa0594034808d015201c4063949b2506144c0334071811a4e9400c4067a926031c060801103e2242c0ef80e90f0e0a5413a89310fce07fc1b1401980320234a4980a902ca07c400c801300ea01a40ef8067194201fa033c16503e2077c074897b015200640098075011a060a00cc067002602a403a8165053a2894038810d03e2095c04683f10022031c240829525120d7400c80a9053a0434204808d04ee07c48bc82a28033138c27582b90d8a110c00c865f080e19f40e9406780e20d7417381650152004c03a829d144a120414a9289021a031c00883f10812119c1a58069011a09dc0f880fb06320afc251812d031a0ddc1bd876309aa110c02184eb0416019c2c3870500e62a9c7f784fb0ff21e3cb228a8f07162faa039c731253a2c42038c481002602a403a82952512059414e8a25021a031caff801107e21024233834b00d2023413b81f101f60d8c03886490cce107412b807328ca35e40d083ab01aa062412f882f177e52943fc8835098a0a2c2538826831303ec11380430471035663c81f480e3004c2048467011a01c2039d28909c60ae42218e730672074a038c34b06c6) (ReplayFast.packedGroup 6 0x3fa425d84c322ea4f3429d918308161edc4bc87030d8a04f4296911905ce074c08b460b80a207fa2ffc4a31fc90b5616a836287bb025c4a64271a98209c41ee45fd8be6530484243ef811a0fbc02e42e985fa0ba417f8fba8bf701e40b743958ba209b21c8c9cb072a01fa1bec25f06fa073c1c8457b886242ea266d5ff2c3e0a7221ed16d224e45c43558fe2883300fc48e43078a7e14e48c042db845a35d4b4b428987d6456a109c5f524cd075e1168d0f1f110726187857a813314fc40840978512370404c95031a26075c6db853919b207246c482891b8237346c382f70426025a144c0971a2633641878543039236240b68213902231820e4c1c91b6e075e201809883930d2c04c81d70392084ca81816e8427084c6c38cd92a5636ac04b82370aba370434083070c5612b420c4213812e0b6c14482131b810b6e1a58d228513540c04cc0991b2602bc6898289087a369420582db012e128463042db9f3617ec6c982db099a01f22fdc5fb1b6e02646c98437087a367c6358da48bf73e6c16d8d928bc30064a5845d78d7e1b1420345d58e2e1a1a22fc0f108bd046608c89e688fb3ab400e847c8b9704a42fd45c9912e47f22d2c01901f5168e342819e859b2fd416684b680d7012c035459f8032017219bc3371505019e8ca80668b33380427142ab8bce0aaa2c9c51d237208a22c7c3310289006e7ac84311f62006c7d781f395e64a0c006800f1e31006e7a483fd086207cc7db927f007a3a942a88489006a14fc1f58f9d009634647c38f9119aa3df400d800306ca386c7b341f39e9200d47d8853f086216dc187853b095a12ec67a92d303e61d9c3b2874910324a9465f9692800714fc00145878c9a004c21340a7814e03c42144431a2c610d48a7916308620ff48b6457b806a24b4a828c5b0ecd159e26f8e328acb06944d1453b861e14ec31584ad180e1f643e98769105219740f940e78dfa039a1e0c111132d015e02b8988839700640e5427f878209fa2a5d2d91fc1149e0fe8dc88a4315347bc451f803227521adc35b2df11436057837089cb09bc139862711f11366831807f016e275226ac59515e113360468b46898f0a8c6f042a5a5e20a92262d11f227e08f482544b78a9e1432097d5310986148ca8d84a5194604ba239c02b040a214c3af84731d1d129e01d90b6894314e40244483809632dca84405b8416025ca9d805700b62302237c1af00fd11a620180b488b3121c48e44538032034a228d49b00b9111e1458351176d006e7ac8f7d1f22006c7d744438eaa31740d3443996b210e45a48389178510e635683a11c8510be01f90b6885707b4008939321de032c37f4427884e27e423489f4884f11b423b8b5c8107020c13443dd88ba0ac422f43cfa03612b49194103815e040a1e2c5a711490f0e114851d207d0eae62389a0875318b473640eb8de21ba420380ea873327645748aeb0fba2b321c8d47b10850e1e36492bb1a210dee2d289868687001ca9a433d895e1fba19cc23b06060532193c23f012620fc03742fb80520c3c11f8c4285d714e445b940485c314e408ac23f00960452166c01300f90af637488808573324c4938e7e856f241cb3342a38026100c02e42a18eea1e741d341b183621c0a125c40b123903269f19314809f013c03e80c9232a543caf3404f84960a742a8804e852718eca5a424b84960a72140c1ed11b109b6abd8bd284a31b4c832848684970ff4970804f0a264b8c954957b001218740af849f0192266c13b856282bf0fac22e400984a200242a5804e8013057c004824b0da109162048f36801309442a480110012163c0af826d2826030c06581ed01221f7c37f8669291a18e431d94b51bda008c1408245042e1e42140c0c30022032c37f8ded10ae320c14a426daa5e057c125c2951026092a128c29d02bf01f4064808d12fd002611c80c900fa00242018239019609447cd8549018600442048ca10aca1664099840d07ee4d2c0af81ab038e118c587425d8dd25b92128c23900124b8465092e30806092e204891c84730a7410ec01900f9066e36286bf118e1662099c6c50d7e2344835404f81964a0a004c0110ba220c487380092a5e0a72004c71b002220c487385910b16165c00485230bde5234206804f062602d464f874d067e1f0c13182b6809f165c00888310b16164400485ef0a461c6c0278c41002220c42cb858b0b220024873835d291900262e8871b002214bc8f6819b001204ca0e8d3610a6105e633e849f15f1012602482310229057e0e7817b0a41013e0e88179013100260cd871b25d2004c37c87010bea504cabd85f306c6056c0f6829d015e068c06580c3118223a449d815f009e005c004863b1cf25454997840f04aa119cb4b81190b9e143a0cdc011043a1c042fa94130be617c40cd829d002606940d180cb0186366405a804f133d066eabd85ef282617cc2fa8013052a0a74aff8275034a068ca5a863b2a2a094c125804f067a066a10ec71b28c62f4c2c88bd30e3600442c58709047226fc10e42398e3600445e9858b291a225210ec71b002222546aa8059106e0dba10cc53f1ccd07d681685a3202907c6a2982ea806300c40158e9883df0e6c1cc807e83a714542888a9d1935061638d85490d7a171c309895f20d5054e00680cb09b210aa0a7c08f224e25140a941078c32))))) (q (q (q (ReplayFast.packedGroup 6 0x28e205852a800300046d94099814602841e040019b2a0264295840b0a56370c0dc881700020fc416e40019b8606e440b852b0002041c0978cfe820f12bc19e810707b61eba000cdc3037200041b484af04f90f6e39083ad19090da6685843519ed09f629580011b8609f420484311d190b760008dc319e2390472684af020e10d471c41b9805a00dc62a410789e213bc2618c22813332ac295809907fa365204cc09907e2370c01980010882393413e84af1a150266000840908823a32000cdc3013208743bd82dd0a56041c0008033086e1e2c40b8e5325be39dc69e83f108163904642855b2a6608fc3908368800313d42798cc10952205cb4f8001005a1f5462787bb07ea0f6c65c4107813232ac6e1821d0ef60b7429585410f121e2c00c85a708160fc408384f300ba06e42618e831c8e322c4468dee8f1713d42778013037e11fc05c8a288f131dec16e84371b411e1e8668c690b161c6c57686130c791dee6e183fd080610141f584b109820f5ca9987c10ed21584b5483d8878335dc20f8e1685bb14646e184f308120fc42058e2b1c2631c429a888d0b4a3792148c6152b0d09f60cf8111a55e54ca04ccdc304fa02642958d6d1a2a363c148811118c600ac3ff875f0f72107c6d082dd1a510a4603e8099803202642ed80d30372137c6d94099802601f4295801304fa034c6c7847f09ea13c42778d2916ba30648d88e0b013109f66e183cb0a56006414880a112b60f0430c8d9518c634546dc8cdb095e09f21e5c019025509f61878900837f13d4277801308fe01f45ae41b98dc613c40dc81bf0db213bc5b58a3904fa30da1d6c4f509e65a5216ec48100f9055e53e8b450b862f9a041c1af0ef607b420183fd07d612448ca81a70bee0f2c04181ed2726069c03885870ac5020e04181ed034e05f49c99195080a006493f8551070e1afc362800b02ae242434287eb109650d4b4b899b0759055e4398cd5069607b49c9948d0886096c2c386410675020e2028873069607b49c9801906c2302416e80830dda1904a4683870b0e110c12d40838106055a16ec2dd1d020b7a248c491093d1dee27081ae8ef330145dc838d17a90b867a090b905c248e23b1c0351a120822253c1e72ac50e7e008808500f214ea1b7c3f7080617f41b7421b972e0e7c10d8792873f006423b8a068437086c5cd835706aa2b542538b7c84372e6c5cc821b16621d8c1ab835506a22b545be8b89012224245cb839f14e11d8e00c87631731086e00c8b99140e086c5cb86b517360d5c3bc809115a91de60bb877586962f723b1c763140d086e5cc8019140e086c3b1c6b5172d086e538801917322e6c503834b06ae0d541a88ad516fa2e24048821b172e5a245ce86951722359234ad1b914961a544dd439f873e1e623adc3a10519175615592f30ba91d5e65d804b14751d365198c268cab1fcc32a42fba3023c047f5917720b60bec8c243379b5e00ac73e4097812e0cda272c09709c904be04b812e8acb025c2b2474b812e40fa1e1c09707851cc604b88f88363025c0d84281812e0a02099c0970265061604b81848337025c0cd42b7812e0ada033c09700cd031604b80c48e4f025c393419d812e0672384c09712a9151604b85448e07025c6cc4637812e18da147c097051d1c0604b90f08dfb025c7cb46fb812e23a237bc09711811bc604b90c48dd3025c81946cd812e3d72355c09716f51a9e04b90028b5f025c2d7469d812e239234dc0971a411a4e04b8c508d1b025c4a84687812e289a342c097137119de04b8a8284f3025c13c4675812e25c225fc097097d19ae04b88e68ccb025c470465d812e237a329c09711a918f604b863c8c9b025c468462d812e233a305c09711990e2604b88c684af025c12b4379812e1de2028c09700a10dc604b869a84cf025c38141df812e077a12fc097134907f604b89b481330e841c48bfc80af015c1bc80190142199c680878b05ce15240678291001656bc01d84eb0f6e026412f82668133089c869917d20ae026477e4057812e0de405081fd03da032c37f914b0cce0c4c31d8df119a2015c6418e0f0c15015e18982e703fa032c050914b080a018c37f8291003202bc12f862d00f602441fc84a30c4214eca6080d900ae266c7c4900d00d22bfc1b8910a86f3199c05083791be209ca1bcc0970032028406988a306260de40f68be501a200ecaa48d010c9a094c114891104ae2c54664464d99a2199c2918e9d0ea904567dc8fdf1fd23aac18381148c97025c47c82748c8f59a460f44c59fb6447c82583030989190e54d8642898b44ec7ed9133098a053482541a183ce179407081a10b71190e67c807e8c63470c92987e10d02493a316c6ff0c950bd617982f51fd9187e82c8287230118767f290f88b971bc445c43758b52006403e85dc803b003400e84c8865f1e943d0878f0f2e0dd419745bd8cbe1984297453b812e07b449744c98f12215a253c5972bd511be009859700fa53a209ec84b21ca11ba08bc6c51df902b6056843123020ff402e840b0f6d02b605683fd229d02b62d081172302132403e84a7027a460c8bd8fe910f2416401c84af0a7602b42bb88f68a77169c6ad8d390976172c8ba44c9822e46041e6805d0f6d04f604b85a712ca063208bc09720b216f41e685a1045a11047bb917b00b6028c70e84c91ae6) (ReplayFast.packedGroup 6 0x56820d4c1ed018602b400280192526073c0ea933f035202141ee41ad83da030c2d4939d0359030e06180ef815a0c6a061c005018603bc088c71b283d03be06180ef08c2044426f80ad00321ab40c7899b026e457489c90532b4624d4143820f22de026445384a481df137c409894101dd04460028107815a00440488bdc818700144b080ad83720444061829d10960d2c05640c3803204ac08881af0d8e196c00280190ba2165c06180fb0c4a58842f982b9232a07140f688e3020e0d22061c0050b2e171c2e88111003203ec0614111822206e61b08004822306e4368811102ca1bda0dfc2ad230d044606c8111015e0d2c00c82b90516263c38984a704d106e600c812b02230444097c01908a1044638d8005002209b42c686ca81f3504402c40a3855a19d202ec6ed0662251a002c0a3000a0174548805d01460014056406793de2d0c0f5871925b21ea43fe8b4308ee140a02ec05d0696028c0028067003207b408380f900b20436aa4815b0076151202ec0a300ce07b402e8107838a135c9c985a90e6209ca02ec0a3000a019c15c8019041e03e426f949b00ba263c45384cf094a3f9202ec06701f2526c26f953d0146006400282b900ba44c47ec9121194e12bc0868167099d03e605180191146019c0088525269614ec01d803f00ba4cfa033c1ed2af6019c07c91952526028c00281a70e4e212c3768b3681f3019c36884df2af6028c0028019034a32f407c8a91015903e6068803f0076083c07c82b90516263c08881070cb2133c2bf8fe51bee187c45984a482233c74083c34b2a920162033c25d0146001400c8067015e228c15c81072cb6398c05092b900760dc465082db0731041e4f78b432c622cb2033c0a3000a019c12d8a91000a028c033825b015b0ae419d406783da019a051c01901460874368834b00120e540278005052a204c15c898f0cb23c7448e96db0159028e0048395000a00640088bdd08162a8421e40058636028c00280f992fa09b2002c0a3000a006407d85d10b8e0a8c061c71b063206bc2b3801900221ab40c78625132a58842f98e9d04de026426b842681470c6400281af0ace0064356818f014603ec1858de10132266c6818b3f0b42135c19888130b69028e18c8005035e159c1a580190d5a063c14e884b167e02647d183fd1fc9001600c86ad031e0014051803b007e032c18c831b0186017436881a3034a159c7f280f9056e22cc650830125722fa4243841b013103e600c8fe506961ab40c782fb00e6596c409891b0132121c2e085b50b422c4a061c0050146003c18c9385063600fc00c805d0a61028e002801906360c6405181a50186114438d80192af6097464e826d06f20dc400484e50601030e002831b0632028c00c80f90696041c14a804f0012030c2b380110dfe1bdc43e85a10c39041e18c8e632cb60c0459f92a916ae3e8a051c3190636001400c86d1014603e618581cb114e0c02051c5d10e36083c07c4099a0a63f8c2169170800b0d7418d40018a5600041f88d9a800300146d681bf1b2a14ac2048db90132000431c80a30cd206e417395330f821da4000852b020e36bc6a1812f022234c421a8d4a837300042958107191604bc0888c7d086a325204cc52b037254cc3e28098837300042a4854d020e3a34218812f1d050266000854d0a5654cc3e087690372352c0fc80991cbd07e6083841f1b0602847068d0b1eca0c2413b8daf1c6a32520dcd5330f821da421a80991a6237ec67b82871ec90266a9987c10e7214ac083812f1a8600e42058c8b047e4af2025c07d070d00160df80050372041c7128df503f204a427a84f30032349413e82dd006a08243b1875f031e1c843dc87d30132126cb0f850b18e2012c1f042dd8a32000429f85391c5e38ac30c82dc84fb00046fa8277050e0e1c71741f9861234920dfc0012a5e041a0dcc10719d60002002c0050956336a002c0050f5e1c840dc400589e213cc0df84950926001428383d0837f1f543dd81b9aa6606fc1d681b9081213020dfc40b081a12c20c6c07d0319041e6558107017a09f422081f90a560da40df8d0b032a38320dfc1bf00010da6655827d086e33dc0ca8dfa820f13bc08384f3155507e6083852b195607e4009847f09ea13bc54f80b7145107e60fc827700020f640c6836883f300640838cab09de23ac03e8368820f06bc1e0852b0002041c36483da820f13c427984ef185e0f04295847f09020f5c26f83c10a5611fc655827d089e130c220827d079a000432481f90dc61b7c36c84ef1a1639346df8107184a30a4304881d0d650f0613e83cd195613d427884ef18320fd422084130986137c6088d2b0a5632ac1e08000882714ac27a84ef09e230640c08cab06d228c43c5848687eb14ac13e8cab000210dc22083d91cbe1e2cb0143db890211fc16843d984fa32ac21b8e5687af09f46558001086e110472f82dd1cad0f062d3878b2bd10da613e8cab08823a1a16ec6c905a109f613e8cab09e613bc16e8aab182e120405b8a3685bb0b7413e836909e213cc2778c2f182e137c240847f186a0b442cd8c3086d3389416ec3fd04fb14640009503098215442b081f908060fac1ec84b107ae14e4a99804b0f8234643b484131b5e335432041bf8a9a06fcae541b9aa660eb464841118c723442083c1111b39000629583fd0001)) (q (ReplayFast.packedGroup 6 0x222c92942b7a1a25b0c681412b8bb2121c2d386d2818b0314361812a8563000c168411382260b42149c54704a50a3e4b48e148507244415d426da1420d5c136427d807e034c067807d2bfd061ea60818684e708ec898426f85b20b4c1b1426d93d20d3c50f426b82fa176a134c6c304cd094615c9519018500ce019802d00723a52125c4af229d092629a9336848715ac2a3886684431afc362826683f311fc151836e839314d411f81c8830b4e9c2a4871b030a451a0eace3d0445072e8938ef91fc6452419c9168838b435c780823120b5070637586f90cd643320dfc28d16d9047608e9546835f1c4c253417f8ef25afa0bec00301a505de9448295216d045e015966c821b0fa460a8438820f45a47f1926d0ad2436a077ca49159a2bac41e801913b102b6455839b23ad020e203822680e30e7c99f4067a93606ba027c0110e9d001614f81770ee5000e0338003009e001400c80710106519c1078e788107019c0f68003009e001400c948d0eaa1a7c0bf81ab0d8a083cafd890f021a0ac419a826680e3019c001804f000a52d40418071000602b4027965b152203ba07ac53f024e1d8a041d48d0ea9019e0f68003000a07148ca88e303be05ec73c8071000602b402780191096030c548806680e3000c02780050d9201c4a4d81ed269614940d588e3030205ec84993b116a244f2038c1c1000900ee35e86c3030a1bf2001c071000a198432f80ad009e00640f680030626020c07a86c50d7e54bc0d1810d0c160c040838813051e398c01d8911016a15c44ae891c81eb07b4a32934b0a4a2f949a686530e9600ec3be8053068d020e00181ed00e2001402780190d924d2c9a6803b07b9000e038801908a2001418894b506ba21bc0f6807105ce02b4027818f01061c6c362934b0a4a1dbc329892b00061d54699851b19421cbc9a3811722e6415c07a81bf050e187c7f5904102f906fe89f8fdb047e05f609489d281eb0c1c07a81148107001418894b510de07b4038804f0106504ca3285250d3a33b400140f582521d8a001d05722e645f487f913d0006445a041c071009e00641ae80ad03da001418894b503461afc305886f041e24ac1a586610cbe020cb2d8755020e03d2041d52f0022020c3b9872b0c8e03d658e8cec810701cc6f58cf3041901c600286610cbe013c00c801103da21bca3e9393035e05f403886c90d8a1afc0df834b06ba020c37c87cd0fda16bc2438e64810707b4a3b9093232a51f4133801119be1b340398637063e119404180f4837f21cca818e2c815b06fc00280ad03831b240d741bf800a02b436481bf269a4d2c292839e837f04bc05641b9a236416c17b8fea8003000440541ad80024dd20d4c0010f3d067600081c082f30004372417180022022083c04f000a0044ac685ad08860a4c3b940f59336121c30040ad815a1f7c002804f03da06ac292934b02fe05ec1cf8e79269a0d2ca4680f4815b02b4002804f109607b40e2919528ee0e7c4398c0906960d840a280ee815b006402781ed020e043400286c50d7e02b41c485490346083c00881710c760c04172852f1cc609ac01d819c82e300140f6804f296a0c4c061948d0886596c59c893d2659041e00c804f041e00140f6834b06c20d7ca4695fb296a03d6221965b01df0cec061c24317da0bc47dc40ad800a0064027820f034654bc45186bf0d8a07b4815836106be5234afd94b5088602b4042816107b902b6126868720ca2504243869a80a345f48a6843b22d5013e10e829d043a0a5400c801103da43bc06586ff043a0024027800500a2146c29185b10b5a098c2d98bd3236202b436281a30dee523413380c302f2008a061c0f508b102b68d8821d0a3600240278589002207b487786ff04ee00140c78525035614ec0bd948d21260b9c3ef93b11fce051c3a3876500f21684a028fd480f3014c948822480a3014400881ed21de032c37f821d000a197c330852f00f2504c29281ab0ede2f9429d81710442215a03cc0190022001432f86610a5e08744378cf5001207b487780cb0dfe013c36286bf097e01e418894b5123a09443254079802208740f690ef019621bc67a804f0496452a028c1ed01960024002841d00a201e47078091181218b41264079802207b487786ff001201e40df853a80f3085c03c824c80a3001420e8009009e162400c801103da43bc06586ff043a014483280ad002e03cc37b941310a2529c1b18bdc815b004437f81ed031e14ec01180a301ee04842d090d1090e3f8c829913901330c24a9a4051800a1074004804f0b12095400881ed21de1bfc707864b03561c0ca5a85a10ace014401187e702420b5402c90491fb237a438f84c480a307b40d58009000a107438185a109be006400890ef0dfe077c02880f517ba43441a587930a1d001600281070352137c06180ad000a0064356818f035a03bc0dc88a7128e263c0e5849f1fca0dfc04c41cb97a2086c59e8a1305062f3a0dcc0ef003206b40568005128e263c0dc8961087906e600c8005015a030c0d481ad01de251c2bc81b92cb6212c0d28e63257200ec28d8791049106e65a18b2d13de3aec5a241ad815a334c00241a98da20f2c05680050b2e568438d95412839030e0d481ed018602b400280092b5e56843b784c88353030c0d681a90da106b60f680c317c906a60d681a90186) (q (ReplayFast.packedGroup 6 0x53e43c987fb0696177c5e0806302dd0d260798019164e27a4059845714a90d1e0818344867703cc0348b27016629540f2833b10024ea219dc7ab1ac50b3e58180b314aa03cc593838b0f3103ce0598a5501e60cec14540f381e602cc52a8719002627a446987e9059e0d1c581838b108d0d1e3f491ed118a040c2c5867c859f03cc2e88bd2820719ec34a40f3802627a40598a55159211dc43640b381662b2407989e900062cac1d0819081e702cc564834900061d6c59540b3816600644f440b3800602cc56d80f3032102ce0f58103164e000c0598b2a81e72cac46996a5073a0df4a21828b059e03cc1f391948207004c4f481e906d2000c59594490ff6177c1a388d303225a940f68bdd00c6040c9c94369869211dc4f44349802611d45934347802627a423b833d86961e4a080ca5516560404591433b87364d6219cc003072d0cd61fe808e800b001498442f1844e0bc218fc40d08d10c362a88cd48617102c047409f813e1a3217ec30305fa3f6a182cb792c160a2a180c6ef0cd90bde1db93eb1f8903c62c58d90806700cc6018ec7004e3d42055c0f1004602ac947404f8aa218ec02740ab8156077a178c5a121a10bb6a2981dc85cb154433441cb81b206720c5c7bf16c9053e17b8eaa8253187c89f41079fb63fec18182ed20c1023e7f1810722d604a40f9808f22e218e4688952f1cc9023e829830f08060fac04741299fc6414c093822d22923d1c16387670f6a04a419e917082534524083916b0c7234448b7843518a64572093c14b0806452409381071fc645ac25791710c721524094414b824e3f8c0a5814f22e212bc1f59148829f041c31c83eb229245ac688818a82970f240474149860a1a046e8408f811e3be48b690531b5e1d9c39b802b23260bc2093cfe3020e023c77c802902961d1c82981cb1cd20524093814e8397023c0e585510a920f2488041cb820e052c3a3808f1df200a418f8149033f048420b414f8946444a0a5c7b30eca023c77c9053029645c40cf8551063e36bc0a7419f8d4245220a5d0530f661d940478ef9005224b48c98403033e4522094d5150cc634443f5819a820f45a40478ef9020e45c431590530056150c7f18e69025212b40e5875f0ece1d943e98749103212640a596930976063c35684e922d5072e7f19053020e45c4047892d2326100c18041079fc6023c77c90530056041c84091270396100c8b680930ece1cdc95e82e4820f041c8b4808f1fc612ac09491490aa2100c7498cd522da44e41858bed20a6464c4e94107811e0c3419a8fe32326100c0834335861a023c840430d9fc63d1c186431fa0a6251417b912719aa444a186d1690252023c77c802902921d1439a830d22da379c95e82e522910c3604783f705e23be20a7c40322d9023e0b68405081a023c8938fe3128a053a0c5c18b08fa0142185cf73032a44e2083c40d060215248a491690956414c7a38c89045a3eac9ae82a3020e44e2180d17122d245242a09053061e14b20a7d0532292053c8b8830122d612ac8b486391a22314c48e4301991245220a7d16d224e452434084af029e0fe488042fb8bae3402178d2bd22a90b961f5915484d31af413442db80f6021c4914291816e02e403f402d85b6004c36486c121ce000c06982dd005a0ff4a8790751422323c3db89d4805b173416e8011005a1d3c57689950cca15cc20580b4805b004c36486c121ce000c06985cd005a0a448d9402d8c521b2416e86c70d5a189431e8379081600b216ec6c70d821b24356838905b6100c87386130b8e2bb420687870c520de4016cef1224244c4894918d005a12a42d142db8d920f2a045c1cf0766022cb1742d582e237fa12fd049224237a4644422f8e3a1a4a10bcc2518562fc41aa8bd102b60d5c589834b01224cfc552821705923f4c600421798560d542768bd083571c4c3458e190d2d068e218902e814b00e40524183806e00d49a24077830658245c280771d7657620c1c28d03062a140f08a1483070a345bf818317bd05ee05b940c827b1c4c3868c3c826b0a7409e40d1806a316403640cf80fa12da00dc43f0035020e04185a0814f01f41e28f5508b902762028019013a00fc93f840307fa526c31080cf0032029c04e92a904fa24442b240cf84a61edc68180ce814f100c1fe80a729361882053c09d0806094c00c80a7085e09dc1f583fd013a00fc93f84030f6e340c31840a78032004401f80a701a204d424884db27e654ea09ac3eb07fa006404e84030f6e0adc01f927f05a5034604e8a10819f3f8c893916d1df245c44459168814f1b9c379801907d60ff422e899b07fa006404e803f24fe100c4888e930a2a0b4c12f933903da375a04ec019007e0274068807d019e100c03080a71d26144c1268011052a14949a5853b11c6085c64140a780c200fc2018e9329361444053809d813e027432e40a7849a016c06781a5014e302411540a7819e034414a81a3049a0ab432e4061869600fc93f840307d60ff40b2827d00063a4ca4d85110a26145431081ed07ba09dc14a81350dee13840308017014e0b542d040a78c42340c18685630912128c18c828b15ca2ba45738385045d0186008875900c2029c354413583da00440d585f702f6117c09a42d5855a089a030c0110ca60f74011829500c203cc64142d3a046470c9248f33249e) (ReplayFast.packedGroup 6 0x333c87780cb16021bfc1c681df253a07dc1a58063267d01a600c89e7031e026c5808175164201a4b46923e81372c6c0598671162600644f381e101362bac32b839b06aa096204dc09b16424df4563810327ba035a04dcb29074659e2046c00314a5022e28985230b4e3fe202ece49187e53bc80b405980ba012a028c54903360aea025c403009604b4028404b8032100c20680110116151c2cf804b00fa059c08985970b16185c05a837b04ce023495d83790cf20b7418a8058811b01f40b385470022162c30b85970b3e03c457689930b4e411470f824301a60c5c046818f08723cba045c08f1336023c201891b021e570c7d085230a264bdc31181dd076a3aca02ec08f0032004420180cd0216246c02e858b0b224a64045852f0e361084270405d811e100c00c80cd0216246c08783f72982026c055805d18ca02fcb2d8b3e8137100c00c80cd0216043c047891b07ee5304206809b02d6040423181cf02a616541b086690572263a0a9cd030dd2341c21d81c4820316ac22d84cb0cb9026e1fb94c1003200442068c651bbe118c2ca8d030136016c984405d87ee53040478011081a22cc0558c6508c62f7400c80112a762194ae48101237201744c740ab8a46132c459801900220d8432e898f08b6054c05582b882a708bc38e83790dd9022e29184cb0032042c1fb94c10a2a14742cb836f00e6022c5608294821704cc08940cd80a2145c03e813325bd022e1518073053a022c06685970026102420183f70cce023c08593f5031a016c176410b819a199c0b583f7080605b42cb836302b61024499807300260044440815302164b1a045c409002201cc151829504c603c420685f50c4e03342cb840307ee23ec045818502d60994960944703a2002c2c984eb02b9074614e80130e01061614a818504c609920c2c01309d6304c868925081170fdc47d84030026004403982a3052a098c078829d25824d842fa86270b2e032c1328185252e4374045826f0579061615686f727e60a0404793b103b901ce20182a3081201cc0098610819b10241518579030a0742039c2cf0b2e0d2c00985790006102404782a30b16100c06681d705b20d741128051021e247416b8cd7041e3ab40399255093a37ac23b820c85b30a2c4f7818b29110b5e15180cd07ee10240478003002203c42c38d5d2d86108448642cf8812023c15183f7019a23ec2c340cd802609dc425965b05ae4ae43aa85f50c4e102416c8377059e0ab445881df03da0332167d65b109609dc16b8011059e03c216cd65b109609dc16b8755257217d4009862324de034a16bc40904ee212cb2d85b30026106473142cf8022165c28e85230a2a4ae43aa929702d2073c1c0925505ae0d8a0c2c71b0006004c00882cf0c920b64204808f2532061431d80c306ce0a2c1a581e30d110b6616784090fd50b3e2cf82cf0032012a167c40322f50b2e18d82de8577340497642b3953208f411d8ea4823b04740dfc019167d0476159807f05760acc03f8b6d0f2606fc0f6801913f60e345aa939316e602bc2478357023a2d34563806318110ace5b6818f037e0acc3c942bb80062dd2159c1ef168a2a5cac182b329fa2d341a88b7285670d2c00882db26a10aa61fe80a684d330b45b18c2d0b7e2d9a125c0db01ba1c8a11acac5046a091e23b847513aa004c563423589c601fc562828d0f260e2c1478a91157639443c04187a306092c7f4415392fa00449b08235053a0a54aff810b030e091c32585f502a5091e291872905c61a9c00b83bc82a7192c07894a705760b641f38023039e4c140a984dd09ce258a085c2d7021603c211ac2b91fca2cf45ea83a1065107e61ae96f883ef0364286919483e30a2c1ce8c0b0515075e0618887057107564618708839b027405a41c38cce062c548913083830b8493041b1888e0d341aa8bfa82fb35f47ce40f9802605f2073c0e701f1040628a81008207040c4dd407186c201c20d0c00b055106362cb85fc82df11ac0d041698dce172a0acc1590bf5025e0e68096827b1c5c09e411780fa034a01cc039022d059e30981c08267165c0fc41319e4607c2093c3bf09050196032834281db00f407640f985661bc2079c011075502ae2a48132811b00444d9405385920d0201dc0ab00761034046840507f2102c0b681272bfa021c03d813103ae014c7f28b1709460c5c07c40538b42251c0298317282207540b34053928e18cc25180f300a600441ab8ce70e9a0b2c3274131928e02cc098941109463f9412f85750d0215b2098c94701e6128c18b8059162e2b92055c40d011a10141fc840b02da00ec093816902c6251c0558f891d8a07dc76d40ab928e01ec043808d0156044ca2940ab8022106c2dd94c103aa0c5c1658dcb015503ce31989471fca08d4029cfd9224214b4894403b881a00ec20580530032168468181268077004c029854d00fa00ec1f9405381e61534029816d026219a2079c0530a9a05b4098800501e61b0c35e826906260cfc342413183f6147411481018a4618ec636403b802200ec35e80030d861b24202840b011a01f406985a109b23dac080865f02620634123413180222652080c54d291a19a40d88471026218ec2fa8dfc81e7199c2c9866281672c8c07980b3020103ce0598a5501e62c9c03482cf06762b2400c89e91fe20d24a3781c3039a)))) (q (q (ReplayFast.packedGroup 6 0x10e40b48380825b00940968403043a540c1f583fd29360e1c195412d807e041e08382e91fb20c24179905e822f0874135408586c20212085c5c91fb503fe02c824c81f7016412940ef83de1a62076c7530dba5aea04bc0ef15d102562e9966080e745ec77e915927de415a035c53325020862022c253016500f604a8072805f2a1c0428068805b11b42fc402781be217a012c03f013a0fac2028027005a0f5420183fd001a00940228097116a00bc00680ff086600f2022c03f01f6323407f84331e163b2c11e8f2c807b1db4794402f9d4e3a5474d8ea502923a7a016c03f013a101420187770a9e4a0c013809701d9009e201803d013a0ff4016802f216a42e44578026805f00fc04e83eb080a00f420183fd005a00bc0358c8d012e0112017c02f01f63d647a98f5b12920922035c09d007a0ff4016854f25060034201843301fe428c120809700d503fe10e8019007e07cc0678d5b1f26354c4a39684805b00fc7a79071086641cc837802d0599011685590ad214e41c44458fc2807b100c01f868f007a100c04b403d807a101420183fd043a01140858abf01fe091c562410b807a100c1fe854f2506003404e8577043a153c1ba8d812c4252e207fd257249612b48124045807e094a01ec579047e025c01583eb013a00fc1fe8019043a011430182a9007a03fc23c846b0ead03fe2bc8097080a00fc08982d2807b006430182d10d5a00fc07f8137246648bc01e8c4281ff0064b4e40458a7208fc015810b020203fc7ec91bf237a0e4c7c08045031e0e4207fc23f0af200ac4b787f30ec21c94282817d0d0203fc1938fec821714e409b87f30ec21c946a3850523761a0491941019a8e49d4407846d29d9025e20283eb007e0ff400c821d012e12dc12982b70295025e08080190a9e4a0c007800b080a00fc38d86ab0be2025c2fa85f304a60bc2080c21d0a9e4a0c00788a7267101ae852909f11163f02013c09d1eae009c1f590990a6a1a0403580ff07fa42a207dc2b3213900f61e7922e80470ffc011803d049d03c601c820881d706743c182aa81c721dc1d840d783ce07ac4fc40d383063ef2062c5e70e1e183a02cc40900b100262ca840900120c642a3957b113e002400c86ed131e023a02dc01900b500262a380c50a2a00246fc82cb053a208c17180cd8032375a062c0190a8e58cc0fd85130a2a13549fa829d00b61b4205fc56b0b2e0bba056d2c7110102ae10b8cf31849022e01f8298811306a43d0403f843a00fc0018089015649aa044c12f0b3e153c01f8003043a00442d284d70bba023c2c383eb011501f62c3808e807f087403e801301f6167c03e803f011210141b94089807e0d7c044875d0b3e153c2ee926b00fa12dc0098117250613ac6f8800b04560a7c23084d70b0e0f7a044c59f00fa004c08b854f007e1c6c941887f001a02241b985a5283a025cae684d70b0d01f62d2808f0b3e006403e83c50a9e1694008803f1336176c2848f5506f6029c57a846107da0fbc062824c8157153c2cf40679f7208fc7f4403f807e019a04bc615011d019e19a859e807f006403e84c7007e033405f859f0032119c86885f30006033c0af403f8b3e119c05580bf00ce00fc00c80030b4202b406784d2807f167c00c807d007e06942a280970b41019e05f80670b3d033605f8019056102fe00c859f022e02ac2a7807d019a034c01d80be81a717cc2f8858705e2346c26b40bf803201f42cf854f022e033423380bf0c4a168438d84d9051e3daa066cdb5167d02fe00c859f022e02ac03e854f002203ac941800b044e088c28d875d0a42208c33282b92d0a0e9404640ab807602ac00c807d0b3e119cb108967019e1184056c0190b3e01f42a7858724d6135a055c01900fa167c23383c503b5026e05687b0810b07b40ac8873010a1612039c5bf05420622028c47f011d00de2af8fa11e11001e39f8147006e0b0c00384ab222a00dc39f82c3028e050c0908007095e105c88e4007806e1cfc0a18121028e12ac3b48073017e0144003858f082e02aa003c051017e01cc01b873f02860484003814709561da439c80cd0a923b8c04d40cd8e7e01cc3b48147095602fc0288cd5094602ae1e68f39215e17a411d82c680a301cc01b873f0286048420b80bf00e602ac01b873f028604840a384ab0ed21cb402881450199026e163809a80a318ec1e6831d01a6014406b82c7187e06cc18880e3206e0a1c77340d79d9e40ec65690b080a301442a48cd50169034e19880cda0aa0b1c77d823b225102fe25180ab0e7e051c255876920aa02fc01d840d02da4734696925c817f30fc143840d02da469469691fa80e702ac39f8147095e1da41e68073007646142518233187e0a1c8fe40738ed21cfc0a384af00e630fc82e40738e7e051c257905d0ed21cfc0a380ab095e0b1c03984af058e09cc781407384ee23cc0aa856b00e6450c9bc8287230902ae01b873f028e12bc16183cd015617fc88e40ab8ed208b416380ab0e7e19140a340ab806e1cfc0cf8142813700dc03684171d9d02364ec847715d101a65898b2101362c7c00c89e703d201a45948691016613fc0db88690ca21fe4580839d106a2bac0da81f915ed01a6034808c813700644f3806914a62c840f481ed00062ca40c08d03289220043d587fb0bbe069c057870b0022359c42a8ad9158e) (q (ReplayFast.packedGroup 6 0x63c14881e3069604740df816f0e2e16e407184a716ba1e9407781bd01be1e3c1ae8b3316de2d2c0998be8827f068c3c981bf00a2161a016c1e1005901060658040801315240044015802a0682096c00b28a904ae0059380822734a40bb40a38146089a075c2e704a101e603c822681a708c4239409f84ee32ba033c23f066d0186001805900ce027c18c84a306c20d2c6798061050a02cc58c84b91649018603080c780b20ff4027409f86320afc1ae834b19e6059c0b4809f02a6575c3c6832c80cf01841b080590696019c04783fd05ce1e4c01d8b11185223d485e84230b861ac41f2406780b204b2030c36105ce01641a5818f0632128c0308277018e00ec29e8fe51cb6423421182f900cd018606980030632128c1b08059069600ec0308fe51cb609a485e40d380063412067c09100e502f6191832501d502ee0f181eb01a501ce604893c8077087401d80730006087422980cf017a044c0678003043a114c039800b007e16dc8958f75052202ec0a38475091a023c9e485e508160fc477e915904821d5a089c0cf000608742298113048604fa089c0cf000608742298073017b02f47ba40cf8016044a039c003043a002c01f85b7023a01fc06781a303ca06fc04790190812102c1f8818902560a4c3db823500e5033e001821d0016033c089824385223dd20ccc1990376125a110c8230f85014623f8050818f00fc04e829c80d708fc6b0945f00d5029605280c720e60bfc83f40c786120c0c8d340a59f8e0bf47ec400580b20b9c330865f2a5e0d840b6800303b6033420b80a5000a25e411080c6814b000c066841706c254bc1888059002602bc1a585a103ba396c05285992761034e0f3813e814b1e4c6934039814a00e406941f58006114a097cfd503ea0bac903922d086a48da088ceab1f9a12847f4401980320442046c01901190046008812e81af006406b423d803238c211dc0110ee908be00885bc80c30064030422b803209f203bc01900ed04ae00c812a822700640894177803205da112c01909b1088e008853a8427006410942198032121210bc0190e85083e00c898e841b0064136420580321bea0fec01117b907ee00c88a283f3006474b41f7803224e20f9c01921a107be00c899a83bf00644ac41dd8032340a0edc0192a75075e00c94b283a3006450241c78032284a0e2c019143506de00c8a14836b00644eb41b38032270a0d6c01913ed06a600c89fe834f00644f741a3803227e20cfc01913f9067600c89f2833700644ee418d8032271a0c4c01913d9061600c8a0283070064500417d8032283a0bcc019141105a600c8a3c82cf006451b415f803227820aec019142d055600c89e482a7006450e414b803228320a4c0191391051e00c89ce828b00644e8413f8032273208cc0191481041600c8a0a81f30064243409f803228fa041c6070035013602780688027016404180f9009a002c23783710006004c6eb871b273204fc271800b00261334aff829506e656b413a858f1c01020e1ca80f8809b027438d800b1ec24e640018013009a54ecb0f83bd013d0136005871b2732000c009953b009a002c9c08082809b03e413b800b1f6a0464082804f007208143b387370e364e647b0846700060fc413f80af001601340d184311e8615f491d4119809e002c70e8bd2820b002c7da80af0e3603e49cc8f61009e119c00183f104fe15ec026c2770026180c08c8b0914a2279456b88cb01c217b44db81050e7a1cec3c792f10f924f042f1844d0896082c96e855d082a02d4407880306961dc4390927d100e4b2402682c10659046600580130c06173c08c414386a60d54059413f8016504c02c8bd28277056c05f933e826f14e429990828267082ca63412d88ce013a08bc00b29d1029e0058019014d044600d842f086103de0058019022d033e005801904d502fe206840b009d02e60058ce8811b27e44228b5c80bf115455f405180b2013e00586208097002ca01403b8016176a016c0b70059008e10582a6801f04fc09d824a801b037c0bc81ad0f0a0c84998400b801600fc006840d063e02fc99f400d809e003410e800b00064aec02784670022153c0128403076a1712005c03b0bde003c10e804f0046153c00585dc804700ec309804f001b119c011840f0122003201dc04f08ce00eca0e871b0026003c5168597043a00fc2008a4e8077003c0278013007e00ec02587b721a1012e027800f08ce012a007c21d009e119c01180130be65b0c2318271026618940e781c70d761c6c067840f0706003c0d386431091013e028830b066a023c027803f0c32094a027c21d007e023c05a804f04f21002027c04f007e0c6a027c08f0c3200fc3db821d0026013c4a38ab713b22b8c57480b903d25b4c27e404f807e023c30d8615016a193413c94a2804700fc01183f907d64d4c05a402387f2087401192bb07c60fac1fb83f1007e017c640804f01ee216202fc03f07ee094a027c03f07d602d41fb83f1043a004c640872f02962f843db96c7128e0232011c011007e173438d85c707d6008c2f983f9016a017c427887f03f9008e1f5803f26a60fe405a400fad3238c2006c03b081d002e20280190022029c201821d08ce153c01f871b0b8e4a0c0128387001600340078777025a1af402790d1137e044401140a788ce266c1f580a6825f) (ReplayFast.packedGroup 6 0xbda06ac007060101d6003807481a3001c09e40c7800e085a03bc00700ed02fe00381568173001c06a40b5800e18d2058c007043102b6003854a814f001c0f7409f800e077204cc007023d024e00381d6811b001c9ae4083800e2e02040c007155901f60038ba080df001c0ae406d800e2f7a033c00717510196003811880ab001c0824051800e2e8a027c00714e9012e0038b8a808b001c61c4043800e2aca01bc007175500c601f8fb50b42325c77a804921950046008801b8076002a008c0110806027400d853307fa0fac2028f4d01d2023c7b78e990062020c080401b8806006c19a4025880a00dc02180250015010e008809d1eed00de00387b704a601a419a80a7006b181c00540338f6e0112015c00704ee07d404f4029800e2f8c2df8bde803b001c1074019800e03e2008c3fd0021004e1439132802310fc047400b802200a48a88feb003a3c04639801320b641040058019031e048404c91408053007482d8403217a0c1c8c08feb1e0200a401587f307fa1d7c3b38761011e1c8439b87251ade0a22015d05b00563fac18781b9061a4612015cfeb003a3c04897905b060601648c0830701260c9c0338d1900ca456c0c783eb0017007478091510016033400c401d800e024400e840b03ba023a00ec16d081a1a92005c0070ebe1c8408783f1001603e200cc7670f6a3fac42091cf0956105c8bb40139fd6416c0088daf06124502008c0592301002e2228cbb22b5001e00880070016004c06382448027013c1fe8011000e0542008c051000e002c944829700260044003801908ce0cf41a581a316ba2dbc07081af028e0a4200cc01100f9004e944800700160a5c00c8011003a013c2338013158a147c55e80b301c21c4424b822500664412009c013003a1eda009c011002604e200ec0110812023c2c38013a5120432008c0110016001c12d401180a24a22003c0070816013c206800780b20074008835d00260064003802b19ae13ac32e80611a0226f42d0402ba2f2001e0288037003a00441ae82e700260064005860303e6023c1f8802b008600d476a8ec91d5214cc6a38815013a3b1c7688c6f000d00d600c805103e6023c1f886030a72012c01a80550fe61d843928d470b063c94770855500b608a2025c5390016180c7588eb91a8e0a1ca2f8202808700ac00882e700263adc769809d00163d0c790814d08623cfc0408f3a8057006402881f3011e0fc401b801d00220b9c009800b008600ac85d8fc900960274848852d086242c404090b480570b9c0098019001600ac03692bd0e6a1d8432a8201040e0c4413b89692cea077c9e983a880db407491d82870a7e0344aee8065031e13ac91a4043803201440f9808f07e20074008803706ba0b9c0058603011a00ac29c80670fe601543b387610e6e1c94036806f0b06010c2aa822921d63f441438065074601aa046c08d013a00e2046c01900a207cc04783f1003a00441ae800b0c06023484d85330ed640e405685110a363e8484b84351d26421a056c22900b64262046c00b0c064af439c88151a8e012e04e8fb4806f006400586031de644fc7ed81370052014467081f3011e0fc401b859d20f100de6708019002201440f9808f07e23bcc89f82e700ce44d2008c01108a609dc00c804f006e004c1f884eb038245e429b4011813a00740b280370026002c028804b0022197437b92f503020a042f5817e8023004c00e816500a2013c025809d006e0d2c0e7808d1f42148c28d928908ce004c089915f0021023600e804f0026149427081cf02ca014400c804b031e0274233816b006e04ac08b8cc3094602b407387051e5e1de40f88bff09f620043d5808d200e2b82046c65705ea4472008c00b052a154c376965b00220e3a025c8e3084a149462584e0806f004c3334033803204ec3c0401d8032007404e80b526a200cc009800b03b6089c28d84eb00a200da019c019027607b433b81cc803b004c00e86670bea006448889470066501c0fe8913260a339c3d84033803a004c3338019128e070c05c8ce721f61ec200ec01312224f1402b831a8033334c005801d0026012c00c822d0c0601441f8803308a608ac2758277052a4a240974033809600740098033269614940c7822d06c20d7c0f6866703aa0ff4098403382ca0d7c1b0801d0b2e02fc126805b00960144005834b0256119c37b8205055a043460a965b01d60fea00ec597017e093410595ad069603948d1813f006604b4382804b08ce00640058051003a18341e3841125124f1406c80d70f260ee40d188ef16de2d2c0468b5d0f4a1ea425380b10f1e1f3ca6394d7024e112200ec051027e03942fa800b003a0a5c1318429078d039602583fd00a20544944841119a60d2c05f804b08ce165c005824d1be60a5c105856f01ca1e4c5ae415180160f1a0a3d2f528f9049e0a88126821b002c14a40818986138200cc0190b2e002c0289181010210c200cc0510b2e002c00c9289028d006600c859719a604ac89f801306c204320a3c431230100662cb8f770b2e051c220800b0032023c1fe8597229d006623380191c0d051e2cb800b230104fe1fe804a8273161c185404d84a61edc026400f801e0662099c139032d03be72794bb0dc20aba071c0e3069604fa071c1e3007e0d2c0c7829b026601442c380e3156203bc19c963a8267))) (q (ReplayFast.packedGroup 6 0xd84046406d80aa30cc40087ab1ab1012e0258067017a0254046806d00e2001c1ce819080e30d8403181fd02c601c2036c02b1669012e05e81e9012a0234025806d00c6140440087ab00ee38241dd931306a20c145978b87085601c203bc1ed02b60e7caa4406d80ee012e04a808d00960d84003885d00f9012e0f68095011a02fc036804a817f07a433983511bb2086a031c0d91222018c42f40bda2ce29dc027821b08f607a438586512a461e4c6b280ed2c021fd433f86af0c0a05c204ac22d011a02f404a835700cd025604a80bd0536014205ec03b001616fc05e80c7174e2eb404a81e7011a15fc1ab80ee817b02540f38717011a00ac00180bd077211e43c986d5174902f61a7835719ce2e3453b8b35020602dcb298b92812b023402a817908ea1e4c1ab814a811b2b5c04681b500d211ec05980bd15ba000c523828d0f260e2c1cd834b06a22b440038347159d02360158ab4810f034c034407b8166050c3c98f4b0cae03e2010cba500422e7a00ec0bf003900be0098252803f016400a802b01ce1c5c06b83b90076007c7a291050daa2d6a00fc02b01ce00ec0058003005e00ec0058003031e00ac7f4801f0cce0c44173911901ea416200fcfe9002a00ac073871701ae0ee43d4803b0016000c0c79183003e062c173806120b2021c03d81610ec6088c0928123039500560a1808d000d00261ae91b9052a0054130826301e64ffc3be80090a4e0f4c04a408d80220d2c015890903fa1e02004c009011903167459704817f50ac04d40bd8076040403440b981921402050c6571c21026e1898107000d022e18b9077000d020e18c8006805f03ac2bf80b8805b08cc493810a803b251c00dc31b000d00361aa86b4800f003400381c6801b00bc003801b001a0074048802d150207f403bc34b0d6900b6003802f005a086c41e801a803b001c00e8ae4807b179c3c188252662183c10585792a0d00b6003802f0036140440087ab005a16e46738ae4803b001c00e8ce7099d00b6016801d00361e4c1a5808a805b00f400d802f0a0220043d5802d176e000c53d800d00764fb405e403d8036007463d8792805b00bc013c03b020100360158b3d000f00bc015801b001a069c28088010f56001c54885b8800f006c017802b001a069c28088010f56001c03f85b903da033a006c01b001a00743c9834b004700440fe400d800e006c0178149001a29bc00e81eb297620043d585b9069600741458ce706a229240458a7a801b00bc2f38007003a00ac00d803b03d61e4c1468e4b29761fd4978802300020524006802d054d003611b942104750006a5d87f525e21ff42f396411c961c543ee8027288a4c54998803d06d60db4000800d0cfe0d643ca8cac8047006c017801d03d652ec3fa92f10f260d2c01581a700462a42003c007051500b612a82948047179c0138ebb097a4cc2003c01b19e6020c0c7801d0056339c011809b1522001c047821328b1008e03b802d017e00ec016801b03ca00bc00e94bb052a0954673834b0ff620843fa92f10142060c2f386b70af2008ca8340bf869602fc2f0821510c902fe017801d003600ec6b2838b011602f6b198bae805b339c00d81e5005e0074a5d87fb0bbe00ac0d3893d005a02842688b3a8143006c0178715003a20f405b927b00de23fc481800e8107020c679801a8107339c1a5801b031e00bc00e8083038a06c441e8d652baa022c57740838ca20e8c65a4077891e006a017c01d005d01be05b849680db0244aa4402f8516006c38c806f03d250ec3fd88010bbe1eac80383b900d20d2c06a808b0106359c05780b7005d006e00d8ce715d20a2c00d885b00da00741a5808b17ae19c40ad8091267e2a145e78b7f036e01dc2bc868101be179c0f38717049e082c99895750efe1e0c97887db0e821e846b393eb032a1104259407780da2dfc2f38717003a06dc01d80c500ee207c40d883525e21a0c9988649041609746af408b842a18bc04740298e2e179c08d933104821b5a00dc02b16860284036801d036e1c5c2dc801b01162dfc05e84a7037606f40708bc917d225044a184d1041609545de8bb3065e00a4001882e817b006c0db8029016e000c542408b836e01b42dc87a90e8200ac5a180bd003a52b46b38255015e022a050c1b7014201b205ec06d003a06dc2dc80bd15d21b5414540bd803a258404740a18b720a2c00e86d515d100362f380df017a0032026c02b01cd0046026840b00210136205808f01220134202816d012644841ab809e809b10ec07b800a805700ac02c808f0076002c094860701320134b2d884b04ee028411e409982da004a015c03b109609dc0fa803b109609dc005840b081200ac04c902709ee02fcab680b8802300ec00840fd9976111400c40dd91ea15b2008c011021d036e05b8bc1094e036c06e80fd0e45022604493ea8183002c035c43b011d004e01f800b011e0044060803f0016023c21d803f0016004401c8105021a004c01f800b011e181c7da834b04121d84392843b1dea108c03585051a9a1c1c2ac855722661abc35882d4821b00fc008800b011e10ec7ee830922650416008803f0016023c21d914e820316fc00540f99632586c0aa40a7a16602aa04bc0a7011d001e0038096805f001c01740ab800e02aa034c00700d103ae0038cae81cf001c08e40e5800e) (q (ReplayFast.packedGroup 6 0x5e0069054802702ec056846707e21e4c03d80130282020436a8aae8027011c5884005800a13aa006c03b0026003404d4013802e007c010800b002e00740068011000e0c6402c85a100260ff4211917907e20bec00c8441066603a40fd82268043005c00e800d0022007c003829d052a57fc18c809d000a01642d0917900b613ac6808041034a028a00bc017003a001c059834b001a0c643248cf301f1007e02c800d0022007c084823f029d007601383610039007e00680591b510076003801781860036006809d002e0074015800d0806004400f83110f6e21cc01d829d046a04d200fc00d08060094006801108060ff40094017801a005c00f401d801a100c00883fd005d005e31d82e4801b0044015800d000e007401f8059002e08b42d08ce125f20c2408a4017803a00fc01080591f6a18ec0068007002e00c40e98668802f005c00e803f001a016400891a3259e001c008802b005e008c18483f10229008e01581d91dd90086006801f8572001a00ec059001a00ac010400d801a005c1fb84092982025a006c011002e003400e82e700560c4401f86a301e21d943ce8ce1217a0d7447a86b1003e54a41b2963301c60e9a00fc00d003a0c447f28022803b004400f400d80b257ac00b8011003a00fc1ae831102d601840068075052a58cc01682ad03b60f0a006c311001900b600e831100220d7401f802b05ce01743af927d002e0a7cb199529005a008e18882e700950076af582e70056004401d801d0046128c3c0825e804700ac28f80690592122c55d8ac500fe0e2c6b2401d802e57ac18d863b00920134011829d2c66033400e404d8636087c01d829d052a098c117805680930044488802b183e0a0c15a854d2cc21be402b82c5053a21cc02f4047815602ec056840f08ce1b5413d403d80d20d2c0af86b5162100de7fe848f2cf500b67e786cf04223aba00bc059008e001c01b803f001614fc00b802d006300ac008803106120442018c02b00223bcc02490c8802f0164015803d008e001c01b8011057200c495880170b1d00f60238037007a00b400880fe805b001c4828331015252bc016403d805608b40238007192e00f41848fdc808f011c0088037007e0c44351802b009a088420483f7011e03046838ef5228a021c865404d806e0c4417385ff009700ac0088eff211a03747ee81c9229d011e1b08036807b00ac7744037804e004402c87b70001009e00880fa8043004400382fd1fb20c248cf88c9148612ac01d91a5014a11f48d0401f80b21eda006c02b0946064a000c01f043a01a40058001001a005405886b50169003600f821d0016000400780b526b201a40fc829504aa02e2000c0b300d2007c10e802b001e000c05d802108ce00dc01e8793001a0a340138000807b037c001806914a205ec013c00307360a540038255004d00de059815503661e4ca278fd3041a001c081819a804f01a438b80b9295a4c544d392f102061e84b3d95928043027c047401f8056003c026801f000601fc010851f107a2b12010c04d00561c5c048801f000601fc05d800f0bce00841af815b004e00f401b819f06aa5c147e980070fea067497880531496082c023403d801e00ac026800306be009c05d85e703462dbc06f8355000e012c027803d0cde1b6c1a28fad2c7602245a9403d80562dbc0d1804d0e2e00ec001800f0d0600d401e87410522359a027c0bb106620ec97887ab2662039410586f52c75012e5b0835f0c921a04025840306be3f94251808a809700940c3402799e6068c5b78b6116d219c4b0d81ab0c9215e40128b168043013c010834b06c2001c41e8b6f16962d8433980a08043037c38b803716de2c2c5a585d50ce612d40d5401f809a00ac007801f012200840f6803b0016302401383610096013e0d181f719e5012e06880371616035c35a8b7116de2d2c5b0865121e5009e04881ed00e616fc0d486b516e1008601080270099008601083e9009a00ac3cc8b70804300ac00f804d001e0d8401081a90e2e00dc5b84021805601fc007804d003e012c1b0884d0f424bc41d180910bce4d640d18b6f266212d4010404b835a2e0c5b3401f80562b2c026802b0096007c03f404b8c7e147a01bc47b10f600f2007c06d001d008638b884d074619443d287a3106a20b434186db09f1003e0108ba5001e018a010c007006e0d5401086b500a90086003802106aa02ec01b809502f2246448a8a730b721ea43a0871708f2036c0b985b90f521d043a8839b0e2e11e405b813301b50086010800300c62e9a010c007009605e4010821a806f01b40038051006e013ca278066806f01bc001803680df1ab4028806380c6012c5d6400f80aa02540338921124a086c0018a7708f61c5405b927b001e01ba036c095011a024404a808d06c203ea031c0550096025404680370d6a00346b2834b06a2001c5c7806d14f2018c03b406d812a02341c5835b172901560a5806d000e01541aa807110d60632038c04b000605f2036c14b009605f4001818d00aa1c3c01d8095011a00ac0c4829d015e01b40e8835b030a19cc1a880c50af257aa036c38b02ea1602025c04b00da00ac0c4406d83d6012c02a8c3310021eac036884d031901b604a808d0096052c036800700aa30cc3fb882d0b7e1ae40e8807103da021421581590136032c0ff4071812a) (ReplayFast.packedGroup 4 0xb2004401d80030056002c006803500020d2c003857f0011000600187b7003e0054001802b00020092001c027000600140134001800208d2005c00101cd00260008b5a800f00048824003880600fc204800b00d600ba000c059000600040a1834b205500060038003043a012400a800106ae16841058011052a247c12a83af0012179c15387830ffa003c0a2936302d1003e0008357012600a2004c04300ca01149b180df054a1fd2003c0030696001c8158142800f08740018049002a0044007829506961edc019829d0046006c01b800900ad000e00f8003000b004c04c4003803e026400f800508160ff401c821d1f6a0fc4233800303da063c006802f005a1e4c00385290b42029c00b84af22f2007414a82fb0082095c0258030800b02640028013812208b41f883fd0072001e006802100324af4399872101f9001604c800508160ff4009802c800b007c04c8049047208ac1f8840b000e00f400293b1019a105a01ec5ff0105001e023803c800b0014003400fac66003a000c29f000100260038009001d012e14f8079000d0126af5800680830b9c333400d801a4162018c2ad001d00be006904c805b00347dc4025801a415a011c00d209500860068ebe803f0034824401d801a417200cc00d209d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36342 : (runProg 6 (evenMask 217) (s36342,get4 s36342 0) p36342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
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
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h46 h74 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7111 u74 74),(R u1 Z3 1)⟩,⟨Z885,Z4799,(R (R Z7728 u46 46) u94 94),Z885⟩,⟨(R u100 Z1857 100),(R Z5690 u106 106),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2855,(R Z6511 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z179,Z4038,(R (R Z7245 u82 82) u94 94),Z179⟩,⟨Z1085,(R Z5108 u106 106),Z1085,Z1085⟩,⟨(R u100 Z2063 100),Z6003,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3086,(R Z6690 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z375,Z4314,(R (R Z7408 u24 24) u88 88),Z375⟩,⟨Z1301,Z5255,Z1301,Z1301⟩,⟨(R Z2478 u46 46),(R Z6148 u74 74),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3261 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4632,(R (R Z7564 u24 24) u88 88),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),Z5428,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2668 u36 36),Z6342,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,Z6973,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R Z7148 u46 46) u74 74),(R u65 Z30 65)⟩,⟨Z962,(R Z4842 u106 106),Z7758,Z962⟩,⟨Z1911,(R (R (R Z5839 u106 106) u107 107) u112 112),Z1911,Z1911⟩,⟨(R Z2908 u88 88),Z6548,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z226 65),Z4144,(R (R Z7268 u46 46) u82 82),(R u65 Z226 65)⟩,⟨Z1141,(R Z5173 u106 106),Z1141,Z1141⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6035 u82 82),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3162 127),Z6724,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4361 u124 124),(R (R Z7502 u24 24) u88 88),Z406⟩,⟨Z1349,(R Z5307 u112 112),Z1349,Z1349⟩,⟨(R u113 Z2533 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6845,Z3318,Z3318⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4680 u107 107) u112 112),(R Z7635 u94 94),(R Z697 u46 46)⟩,⟨(R u32 Z1515 32),(R Z5496 u107 107),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2719 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,Z7009,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3874,(R Z7186 u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z990,(R Z4901 u124 124),(R Z7804 u46 46),Z990⟩,⟨(R u38 Z1943 38),Z5879,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z276,Z4204,(R (R Z7293 u24 24) u88 88),Z276⟩,⟨Z1248,(R Z5202 u107 107),Z1248,Z1248⟩,⟨(R Z2319 u46 46),Z6079,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3211,(R Z6751 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z478,(R Z4414 u124 124),(R (R (R Z7520 u24 24) u88 88) u94 94),Z478⟩,⟨Z1388,Z5335,Z1388,Z1388⟩,⟨(R u49 Z2549 49),(R (R Z6218 u46 46) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z6880 u46 46),Z3397,Z3397⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4732 u124 124),Z7665,(R (R u15 Z741 15) u31 31)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5530 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2769 38),(R (R Z6398 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3651,(R (R Z7045 u74 74) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z3982,(R (R Z7216 u82 82) u94 94),Z139⟩,⟨Z1052,Z5080,(R Z7850 u46 46),Z1052⟩,⟨Z2027,(R (R Z5974 u24 24) u88 88),Z2027,Z2027⟩,⟨Z3009,Z6626,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z309 15),Z4266,(R (R Z7349 u46 46) u94 94),(R u15 Z309 15)⟩,⟨Z1285,Z5223,Z1285,Z1285⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6120 u74 74),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3241 63),Z6770,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4484,(R (R (R Z7542 u24 24) u46 46) u88 88),(R u76 Z599 76)⟩,⟨(R u76 Z1434 76),(R (R Z5399 u106 106) u112 112),(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u49 Z2609 49),Z6268,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,Z6929,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4777 u106 106),(R Z7697 u94 94),(R u15 Z760 15)⟩,⟨Z1791,(R (R Z5582 u112 112) u124 124),Z1791,Z1791⟩,⟨Z2806,Z6448,Z2806,Z2806⟩,⟨Z3718,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R Z7117 u74 74),(R u1 Z18 1)⟩,⟨Z889,(R Z4809 u112 112),Z7741,Z889⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5704 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2880,(R Z6522 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u100 Z183 100),Z4048,(R Z7249 u82 82),(R u100 Z183 100)⟩,⟨Z1095,(R Z5113 u124 124),Z1095,Z1095⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨(R Z3095 u44 44),(R Z6700 u46 46),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z379 u24 24),Z4338,(R Z7470 u46 46),(R Z379 u24 24)⟩,⟨Z1305,(R Z5288 u112 112),Z1305,Z1305⟩,⟨(R u49 Z2514 49),(R Z6162 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6818 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4640,Z7571,(R u79 Z659 79)⟩,⟨(R u32 Z1502 32),(R Z5436 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2673 u36 36),(R (R Z6354 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3557,Z6980,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R Z7160 u74 74),(R u1 Z37 1)⟩,⟨Z967,(R Z4879 u112 112),Z7767,Z967⟩,⟨(R Z1920 u102 102),(R (R Z5849 u106 106) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6558,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4172,(R (R Z7274 u46 46) u82 82),(R u65 Z237 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5177 u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2144,(R (R Z6046 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4366,(R (R Z7506 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1356,Z5311,Z1356,Z1356⟩,⟨(R u113 Z2537 113),(R Z6198 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u74 74),(R Z4696 u112 112),(R Z7640 u94 94),(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5506 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,Z7019,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5059,(R Z7819 u46 46),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1999,(R Z5939 u46 46),Z1999,Z1999⟩,⟨Z2965,Z6591,Z2965,Z2965⟩⟩,⟨⟨Z287,Z4236,(R (R (R Z7309 u24 24) u88 88) u94 94),Z287⟩,⟨Z1262,(R Z5206 u124 124),Z1262,Z1262⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨Z3220,(R Z6755 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z483 u12 12),Z4440,(R (R Z7524 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1393,Z5339,Z1393,Z1393⟩,⟨(R u113 Z2569 113),(R Z6226 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3418,(R Z6898 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),Z4754,Z7672,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5562 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2783,(R Z6408 u94 94),Z2783,Z2783⟩,⟨Z3680,(R (R Z7050 u74 74) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3996,(R Z7224 u82 82),(R (R Z163 u12 12) u36 36)⟩,⟨Z1063,Z5085,Z1063,Z1063⟩,⟨(R u38 Z2032 38),Z5982,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6642,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4288 u106 106),Z7363,(R u79 Z331 79)⟩,⟨Z1289,(R Z5231 u112 112),Z1289,Z1289⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6128 u74 74) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4496,(R (R Z7546 u24 24) u88 88),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1454,(R (R Z5404 u107 107) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2623 113),Z6292,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R (R Z6947 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z767 15),(R Z4782 u124 124),(R Z7706 u94 94),(R u15 Z767 15)⟩,⟨(R Z1817 u107 107),(R Z5586 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2820 63),Z6460,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3733,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R (R Z7127 u74 74) u94 94),(R u65 Z22 65)⟩,⟨Z940,Z4813,Z7748,Z940⟩,⟨Z1871,(R (R Z5819 u106 106) u112 112),Z1871,Z1871⟩,⟨(R Z2885 u24 24),Z6534,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4126,(R Z7254 u82 82),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1112,(R Z5125 u124 124),Z1112,Z1112⟩,⟨Z2095,Z6019,Z2095,Z2095⟩,⟨(R u63 Z3127 63),Z6710,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z392,Z4350,(R (R Z7491 u24 24) u88 88),Z392⟩,⟨Z1318,(R (R Z5294 u106 106) u112 112),Z1318,Z1318⟩,⟨(R u113 Z2525 113),(R Z6174 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z6826,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,(R Z4656 u106 106),(R (R Z7584 u46 46) u94 94),Z677⟩,⟨Z1506,(R Z5447 u106 106),Z1506,Z1506⟩,⟨(R u100 Z2685 100),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3577,(R Z6989 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R Z7171 u74 74),(R u1 Z41 1)⟩,⟨Z973,(R Z4886 u106 106),(R Z7778 u46 46),Z973⟩,⟨(R u38 Z1927 38),(R (R Z5857 u107 107) u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2930 49),Z6564,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z251 38),Z4180,(R Z7280 u82 82),(R u38 Z251 38)⟩,⟨Z1171,(R Z5189 u112 112),Z1171,Z1171⟩,⟨(R (R Z2157 u44 44) u46 46),Z6062,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3195,(R Z6739 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R Z4396 u106 106),(R (R Z7511 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1369,(R Z5320 u106 106),Z1369,Z1369⟩,⟨Z2541,(R Z6203 u82 82),Z2541,Z2541⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4708,Z7645,(R (R Z723 u74 74) u94 94)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5514 u106 106),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2744 113),(R (R (R Z6386 u24 24) u46 46) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7031 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R Z5069 u112 112),(R Z7828 u46 46),(R Z1021 u88 88)⟩,⟨Z2006,Z5956,Z2006,Z2006⟩,⟨Z2977,Z6600,Z2977,Z2977⟩⟩,⟨⟨(R Z296 u102 102),Z4242,(R (R Z7314 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1268,Z5210,Z1268,Z1268⟩,⟨Z2340,(R (R Z6103 u74 74) u82 82),Z2340,Z2340⟩,⟨(R Z3228 u94 94),(R (R Z6760 u46 46) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),Z4452,(R (R Z7529 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u32 Z1401 32),(R Z5356 u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2575 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z6907 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z4766 u124 124),(R Z7682 u46 46),(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),(R Z5569 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2794,Z6418,Z2794,Z2794⟩,⟨Z3694,(R Z7059 u74 74),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4018,(R Z7231 u82 82),(R (R Z167 u12 12) u36 36)⟩,⟨Z1072,(R Z5095 u106 106),Z1072,Z1072⟩,⟨Z2039,Z5991,Z2039,Z2039⟩,⟨(R u63 Z3024 63),(R Z6658 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4298 u112 112),(R Z7392 u46 46),(R u79 Z341 79)⟩,⟨Z1293,Z5235,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6135 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4504,(R (R Z7551 u24 24) u88 88),Z618⟩,⟨Z1465,(R Z5414 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2634 113),Z6302,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z6951 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4786,(R Z7712 u94 94),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5635 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2837 127),Z6486,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3741,(R Z7097 u74 74),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7136 u74 74),(R u65 Z26 65)⟩,⟨Z950,(R Z4824 u124 124),Z7753,Z950⟩,⟨(R u38 Z1879 38),(R Z5828 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2897,Z6542,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z211 1),Z4134,(R (R Z7261 u46 46) u82 82),(R u1 Z211 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5136 u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2108,Z6028,Z2108,Z2108⟩,⟨(R u127 Z3151 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4355 u112 112),(R (R Z7498 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5299 u107 107) u112 112),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2529 113),(R Z6182 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6836 u94 94),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4672 u106 106),Z7604,(R Z693 u46 46)⟩,⟨(R u32 Z1511 32),(R Z5491 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2695 u124 124),(R (R Z6366 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3591,Z6998,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7179 u82 82),(R u1 Z45 1)⟩,⟨Z980,(R Z4894 u112 112),(R Z7793 u46 46),Z980⟩,⟨(R u38 Z1934 38),(R (R Z5869 u112 112) u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4188,(R (R Z7289 u46 46) u82 82),(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),Z5195,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),Z6067,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3201 u46 46),(R Z6746 u74 74),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z465,(R Z4406 u112 112),(R (R (R Z7515 u24 24) u88 88) u94 94),Z465⟩,⟨Z1376,Z5328,Z1376,Z1376⟩,⟨(R u49 Z2545 49),(R Z6208 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z6870 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z730 15),(R Z4718 u112 112),Z7651,(R u15 Z730 15)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5525 u106 106),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u38 Z2756 38),(R (R Z6391 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3642,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3946 u106 106),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z127 65)⟩,⟨Z1045,Z5073,(R Z7838 u46 46),Z1045⟩,⟨Z2016,(R Z5962 u82 82),Z2016,Z2016⟩,⟨Z2984,Z6618,Z2984,Z2984⟩⟩,⟨⟨Z300,Z4252,(R (R Z7319 u24 24) u88 88),Z300⟩,⟨Z1277,Z5219,Z1277,Z1277⟩,⟨Z2344,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z6764,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4460,(R (R (R Z7535 u24 24) u46 46) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1418 u12 12),Z5362,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2596 49),(R Z6252 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,(R Z6914 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),Z4770,(R Z7691 u94 94),(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R (R Z5575 u107 107) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2802 u102 102),(R Z6434 u46 46),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3706,(R (R (R Z7083 u24 24) u74 74) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4030,(R (R Z7239 u82 82) u94 94),(R u76 Z175 76)⟩,⟨Z1081,Z5101,Z1081,Z1081⟩,⟨(R u38 Z2046 38),Z5996,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3057 127),Z6666,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,(R Z4306 u124 124),(R (R Z7401 u24 24) u88 88),Z349⟩,⟨Z1297,(R Z5245 u124 124),Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6142 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6799 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4512,(R (R Z7556 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1491,Z5418,Z1491,Z1491⟩,⟨Z2647,Z6318,Z2647,Z2647⟩,⟨Z3528,(R (R Z6957 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4795 u112 112),(R (R Z7719 u46 46) u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5650 u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2847 127),(R Z6500 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R Z7106 u74 74),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7112 u74 74),(R u1 Z4 1)⟩,⟨Z886,Z4800,(R (R Z7729 u46 46) u94 94),Z886⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5691 u106 106) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2859,(R Z6512 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z180 100),Z4040,(R (R Z7246 u82 82) u94 94),(R u100 Z180 100)⟩,⟨Z1086,(R Z5109 u107 107),Z1086,Z1086⟩,⟨Z2066,Z6006,Z2066,Z2066⟩,⟨(R Z3092 u44 44),(R Z6691 u46 46),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z376 u24 24),Z4315,(R (R Z7409 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1302,(R Z5256 u124 124),Z1302,Z1302⟩,⟨(R Z2479 u44 44),(R (R Z6155 u46 46) u74 74),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4634 u112 112),(R (R Z7565 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R Z5429 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2670 u36 36),Z6343,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3542,Z6974,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R (R Z7154 u46 46) u74 74),(R u65 Z34 65)⟩,⟨Z964,(R Z4876 u106 106),(R Z7764 u46 46),Z964⟩,⟨Z1912,(R (R Z5843 u106 106) u112 112),Z1912,Z1912⟩,⟨(R Z2909 u88 88),(R Z6554 u46 46),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4160,(R Z7269 u82 82),(R u65 Z227 65)⟩,⟨Z1142,(R (R Z5174 u106 106) u112 112),Z1142,Z1142⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z6036 u82 82),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3163 127),(R Z6727 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4362 u124 124),(R (R Z7503 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z5308 u112 112) u124 124),Z1350,Z1350⟩,⟨(R u113 Z2534 113),(R Z6194 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z6847,Z3319,Z3319⟩⟩,⟨⟨Z706,(R Z4684 u107 107),(R Z7636 u94 94),Z706⟩,⟨(R u32 Z1516 32),(R Z5503 u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2727 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z7012 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R (R Z7188 u24 24) u82 82) u88 88),Z88⟩,⟨Z1004,Z4902,Z7807,Z1004⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5911 u94 94),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z281,Z4206,Z7304,Z281⟩,⟨Z1256,Z5203,Z1256,Z1256⟩,⟨Z2326,(R Z6086 u46 46),Z2326,Z2326⟩,⟨Z3214,(R Z6752 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z480 u12 12),(R Z4416 u124 124),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z480 u12 12)⟩,⟨Z1389,(R Z5336 u112 112),Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R (R Z6219 u46 46) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z6881,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),Z4751,(R Z7669 u46 46),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2773 38),(R (R Z6399 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3661,(R (R Z7046 u74 74) u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3986,(R Z7217 u82 82),Z141⟩,⟨Z1053,(R Z5081 u106 106),(R Z7851 u46 46),Z1053⟩,⟨Z2028,(R (R Z5975 u24 24) u88 88),Z2028,Z2028⟩,⟨(R (R Z3012 u106 106) u124 124),Z6628,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4268,(R Z7350 u94 94),(R u15 Z314 15)⟩,⟨Z1286,Z5227,Z1286,Z1286⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6124 u74 74),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3244 63),(R Z6775 u46 46),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4488 u106 106),(R (R Z7543 u24 24) u88 88),(R u108 (R u76 Z600 76) 108)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5400 u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R Z6932 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4779,(R Z7698 u94 94),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u100 Z1797 100),(R Z5583 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2811 63),Z6454,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3719,(R (R (R Z7088 u24 24) u74 74) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R (R Z7120 u74 74) u94 94),(R u65 Z19 65)⟩,⟨Z917,Z4810,Z7742,Z917⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5707 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2882 u24 24),(R Z6526 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z184 76),Z4122,(R Z7250 u82 82),(R u76 Z184 76)⟩,⟨Z1096,Z5114,Z1096,Z1096⟩,⟨Z2084,(R Z6015 u46 46),Z2084,Z2084⟩,⟨(R Z3096 u44 44),Z6702,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z380,Z4340,Z7472,Z380⟩,⟨Z1306,Z5289,Z1306,Z1306⟩,⟨(R u49 Z2515 49),(R Z6163 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),Z6821,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4644 u124 124),(R Z7574 u46 46),(R u79 Z660 79)⟩,⟨(R u32 Z1503 32),Z5440,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u100 Z2679 100),(R (R Z6356 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3559,(R Z6982 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R (R Z7167 u46 46) u74 74),(R u1 Z38 1)⟩,⟨Z969,Z4880,Z7768,Z969⟩,⟨(R Z1922 u102 102),(R (R Z5850 u106 106) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6559,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4174 u112 112),(R Z7275 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5179 u107 107) u112 112),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2145,(R (R Z6047 u24 24) u88 88),Z2145,Z2145⟩,⟨Z3175,(R (R (R Z6734 u24 24) u74 74) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4368,(R (R (R Z7508 u24 24) u46 46) u88 88),(R u1 Z426 1)⟩,⟨(R Z1363 u31 31),(R Z5312 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u113 Z2538 113),(R Z6199 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z6859 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4700,(R Z7641 u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5507,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7020,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5060,Z7820,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2001,Z5947,Z2001,Z2001⟩,⟨Z2966,Z6594,Z2966,Z2966⟩⟩,⟨⟨Z290,(R Z4237 u112 112),(R (R Z7310 u24 24) u88 88),Z290⟩,⟨Z1264,Z5207,Z1264,Z1264⟩,⟨Z2330,Z6095,Z2330,Z2330⟩,⟨(R Z3225 u94 94),(R Z6756 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z484,(R Z4444 u106 106),(R (R Z7525 u24 24) u88 88),Z484⟩,⟨Z1394,(R Z5348 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2570 113),(R Z6227 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3420,(R Z6900 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u106 106),(R Z7674 u46 46),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2788,Z6411,Z2788,Z2788⟩,⟨Z3682,(R (R Z7052 u74 74) u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3998,(R Z7226 u82 82),(R Z164 u36 36)⟩,⟨Z1064,(R Z5086 u124 124),Z1064,Z1064⟩,⟨(R u38 Z2033 38),(R Z5986 u94 94),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3016 u106 106),Z6643,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4294,Z7368,(R u79 Z334 79)⟩,⟨Z1290,Z5232,Z1290,Z1290⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6131 u74 74),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z6789 u46 46),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4498 u112 112),(R (R (R Z7548 u24 24) u46 46) u88 88),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1455,(R Z5408 u112 112),Z1455,Z1455⟩,⟨(R u113 Z2624 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4783,(R (R Z7708 u46 46) u94 94),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5591 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2823 63),Z6467,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3735,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R Z7130 u74 74),(R u65 Z23 65)⟩,⟨Z941,(R Z4819 u106 106),(R Z7750 u46 46),Z941⟩,⟨(R u38 Z1873 38),(R Z5820 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2886,Z6535,Z2886,Z2886⟩⟩,⟨⟨Z194,Z4127,(R Z7255 u82 82),Z194⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5131 u106 106),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2104,Z6022,Z2104,Z2104⟩,⟨(R u63 Z3128 63),(R Z6713 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z394,Z4352,(R (R Z7494 u24 24) u88 88),Z394⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z5295 u106 106),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2526 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6832 u94 94),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z683,(R (R Z4660 u106 106) u112 112),(R Z7587 u94 94),Z683⟩,⟨Z1507,(R Z5452 u124 124),Z1507,Z1507⟩,⟨Z2686,(R (R Z6362 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3578,Z6993,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u1 Z42 1)⟩,⟨Z974,(R (R Z4887 u106 106) u124 124),Z7781,Z974⟩,⟨(R u38 Z1928 38),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4182 u124 124),(R Z7282 u82 82),(R u38 Z260 38)⟩,⟨Z1174,(R Z5190 u124 124),Z1174,Z1174⟩,⟨(R (R Z2162 u44 44) u46 46),Z6063,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3198 u46 46),(R Z6742 u74 74),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4400 u107 107),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z450 65)⟩,⟨Z1370,(R Z5323 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2542 49),(R Z6204 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z6865 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),(R Z4710 u112 112),Z7646,(R u15 Z726 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5517 u112 112),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2745 113),(R (R (R Z6387 u24 24) u46 46) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R Z7032 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R (R (R Z7208 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5070,(R Z7829 u46 46),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2007,(R Z5958 u74 74),Z2007,Z2007⟩,⟨Z2978,Z6607,Z2978,Z2978⟩⟩,⟨⟨(R Z297 u102 102),(R Z4246 u124 124),(R (R (R Z7316 u24 24) u46 46) u88 88),(R Z297 u102 102)⟩,⟨Z1271,Z5214,Z1271,Z1271⟩,⟨Z2341,(R (R Z6104 u74 74) u82 82),Z2341,Z2341⟩,⟨(R Z3229 u94 94),(R Z6761 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4454 u112 112),(R (R Z7530 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R u32 Z1405 32),(R Z5359 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2593 u82 82),(R (R Z6240 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z6908 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),Z4767,(R Z7684 u46 46),(R u79 Z750 79)⟩,⟨(R u100 Z1754 100),(R (R Z5570 u106 106) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2797,Z6422,Z2797,Z2797⟩,⟨Z3697,(R Z7062 u74 74),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4020,(R (R Z7234 u46 46) u82 82),(R u76 Z172 76)⟩,⟨Z1074,(R Z5098 u112 112),Z1074,Z1074⟩,⟨Z2040,Z5992,Z2040,Z2040⟩,⟨(R u63 Z3025 63),(R Z6660 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4300 u112 112),Z7395,(R u79 Z343 79)⟩,⟨Z1294,(R Z5240 u106 106),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6136 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4506 u124 124),(R (R (R Z7553 u24 24) u46 46) u88 88),(R u15 Z619 15)⟩,⟨(R Z1470 u31 31),(R Z5415 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2635 113),(R Z6306 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R (R Z6952 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4787,(R (R Z7714 u46 46) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1850 100),(R (R Z5636 u106 106) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2840 127),(R Z6494 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,(R Z7098 u74 74),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R Z7138 u74 74),(R u65 Z27 65)⟩,⟨Z952,Z4825,(R Z7755 u46 46),Z952⟩,⟨Z1887,(R Z5832 u112 112),Z1887,Z1887⟩,⟨Z2899,Z6543,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z213 1),Z4136,(R Z7263 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5137,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2109,(R Z6030 u74 74),Z2109,Z2109⟩,⟨(R u127 Z3152 127),Z6719,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4356 u112 112),(R (R Z7499 u24 24) u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5300 u107 107),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6841,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4674 u107 107),(R Z7614 u46 46),(R Z694 u46 46)⟩,⟨(R u32 Z1512 32),(R (R Z5492 u106 106) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2700,(R (R Z6367 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3595,Z6999,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7182 u82 82),(R u65 Z62 65)⟩,⟨Z984,(R Z4898 u112 112),Z7794,Z984⟩,⟨(R u38 Z1936 38),(R Z5870 u112 112),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2947 113),Z6574,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z266 38),Z4190,(R Z7290 u82 82),(R u38 Z266 38)⟩,⟨(R Z1180 u88 88),Z5196,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R Z3203 u46 46),(R Z6747 u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z466,(R Z4408 u112 112),(R (R (R Z7516 u24 24) u88 88) u94 94),Z466⟩,⟨Z1377,Z5332,Z1377,Z1377⟩,⟨(R u49 Z2546 49),(R Z6210 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z6871,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R Z4720 u112 112),Z7653,(R u15 Z732 15)⟩,⟨Z1659,(R Z5526 u107 107),Z1659,Z1659⟩,⟨(R u38 Z2761 38),(R (R Z6392 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3644,(R (R Z7040 u74 74) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z1046,Z5074,(R Z7839 u46 46),Z1046⟩,⟨Z2019,(R Z5964 u82 82),Z2019,Z2019⟩,⟨Z2989,Z6619,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z302 15),Z4254,Z7340,(R u15 Z302 15)⟩,⟨Z1280,(R Z5220 u124 124),Z1280,Z1280⟩,⟨Z2345,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4466,(R (R Z7537 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1422,(R Z5390 u106 106),Z1422,Z1422⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z6916 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z4771,(R (R Z7693 u46 46) u94 94),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z5577 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2803 u102 102),Z6438,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3710,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4032,(R (R Z7241 u82 82) u94 94),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1082,Z5102,Z1082,Z1082⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4308 u124 124),(R (R Z7403 u24 24) u88 88),Z353⟩,⟨Z1298,Z5246,Z1298,Z1298⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z6143 u74 74),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3258 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4621 u106 106),(R (R (R Z7561 u24 24) u46 46) u88 88),(R u79 Z645 79)⟩,⟨Z1492,Z5419,Z1492,Z1492⟩,⟨Z2652,Z6326,Z2652,Z2652⟩,⟨Z3531,(R (R Z6958 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4796,(R Z7720 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1854 100),(R Z5652 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2849 127),(R Z6503 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R (R Z7107 u74 74) u94 94),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7114 u46 46) u74 74),(R u1 Z5 1)⟩,⟨Z887,Z4801,Z7733,Z887⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5692 u106 106),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2860,(R (R Z6518 u46 46) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z181 76),(R Z4044 u124 124),(R (R Z7247 u82 82) u94 94),(R u76 Z181 76)⟩,⟨Z1093,(R Z5111 u112 112),Z1093,Z1093⟩,⟨(R u100 Z2075 100),Z6007,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3093,(R Z6694 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R Z377 u24 24),Z4318,(R Z7437 u94 94),(R Z377 u24 24)⟩,⟨Z1303,Z5257,Z1303,Z1303⟩,⟨(R u49 Z2509 49),(R Z6158 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6814 u46 46),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R Z4636 u112 112),(R (R Z7566 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1499,Z5430,Z1499,Z1499⟩,⟨(R Z2671 u36 36),Z6346,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3543,Z6975,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R Z7155 u74 74),Z35⟩,⟨Z965,(R Z4877 u107 107),(R Z7765 u46 46),Z965⟩,⟨(R Z1918 u102 102),(R (R Z5847 u106 106) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2910 u88 88),(R Z6555 u46 46),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4164 u106 106),(R Z7271 u82 82),(R u65 Z232 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5175 u106 106),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2134 u106 106),Z6042,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),Z6728,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4363 u124 124),(R (R Z7504 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1351,(R Z5309 u112 112),Z1351,Z1351⟩,⟨(R u113 Z2535 113),(R Z6195 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z6852 u46 46),Z3320,Z3320⟩⟩,⟨⟨Z712,(R Z4692 u107 107),(R Z7637 u94 94),Z712⟩,⟨Z1517,(R (R Z5504 u112 112) u124 124),Z1517,Z1517⟩,⟨(R u113 Z2731 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,Z7014,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7195 u82 82),(R u1 Z89 1)⟩,⟨Z1005,Z5057,(R Z7813 u46 46),Z1005⟩,⟨Z1977,Z5915,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6586 u46 46),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z4208,(R (R Z7307 u24 24) u88 88),Z284⟩,⟨Z1259,(R Z5204 u112 112),Z1259,Z1259⟩,⟨Z2327,(R Z6087 u46 46),Z2327,Z2327⟩,⟨Z3215,(R (R Z6753 u82 82) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z481 u12 12),Z4418,(R (R Z7522 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1390,Z5337,Z1390,Z1390⟩,⟨(R u49 Z2551 49),(R (R Z6220 u46 46) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R (R Z6884 u74 74) u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),Z4752,Z7670,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5559 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,Z6402,Z2775,Z2775⟩,⟨Z3663,(R (R Z7047 u74 74) u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z147,Z3990,(R Z7218 u82 82),Z147⟩,⟨Z1057,(R Z5082 u107 107),Z7852,Z1057⟩,⟨Z2029,(R (R Z5976 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z3013 u124 124),Z6632,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4282,Z7356,(R u15 Z320 15)⟩,⟨Z1287,(R Z5228 u106 106),Z1287,Z1287⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6126 u74 74) u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6776,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4492 u107 107),(R (R Z7544 u24 24) u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1447,(R (R Z5401 u106 106) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R Z6280 u46 46),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z6936,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z762 15),(R Z4780 u112 112),(R Z7699 u94 94),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),(R Z5584 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3722,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R (R Z7121 u74 74) u94 94),(R u65 Z20 65)⟩,⟨Z922,(R Z4811 u124 124),(R Z7744 u46 46),Z922⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5817 u106 106) u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2883 u24 24),(R Z6527 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4124,(R Z7251 u82 82),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1099 u24 24),Z5115,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2086,(R Z6016 u46 46),Z2086,Z2086⟩,⟨(R Z3097 u44 44),Z6703,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z383,(R Z4344 u106 106),(R (R Z7489 u24 24) u88 88),Z383⟩,⟨Z1307,(R (R Z5292 u106 106) u107 107),Z1307,Z1307⟩,⟨(R u49 Z2518 49),(R Z6168 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6822,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z669,Z4648,Z7577,Z669⟩,⟨(R u32 Z1504 32),(R Z5441 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2680,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2680,Z2680⟩,⟨Z3572,(R Z6986 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R (R Z7168 u46 46) u74 74),(R u1 Z39 1)⟩,⟨Z970,(R Z4881 u124 124),(R Z7772 u46 46),Z970⟩,⟨Z1923,(R Z5851 u106 106),Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6562,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u112 112),(R Z7277 u82 82),(R u65 Z239 65)⟩,⟨Z1167,(R Z5187 u112 112),Z1167,Z1167⟩,⟨Z2146,Z6050,Z2146,Z2146⟩,⟨Z3177,(R Z6735 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R (R Z7509 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),Z5313,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2539 113),(R Z6200 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨(R Z721 u94 94),(R Z4704 u124 124),(R Z7642 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5508 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7023 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5061,Z7822,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2002,Z5954,Z2002,Z2002⟩,⟨Z2968,Z6595,Z2968,Z2968⟩⟩,⟨⟨Z294,(R Z4238 u112 112),(R (R Z7311 u24 24) u88 88),Z294⟩,⟨Z1265,Z5208,Z1265,Z1265⟩,⟨Z2331,Z6096,Z2331,Z2331⟩,⟨(R Z3226 u94 94),(R Z6757 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4448 u107 107),(R (R (R Z7527 u24 24) u46 46) u88 88),(R Z485 u12 12)⟩,⟨(R u32 Z1395 32),Z5349,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2572 113),(R Z6230 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),(R Z4764 u112 112),Z7676,(R u79 Z747 79)⟩,⟨Z1712,(R Z5564 u124 124),Z1712,Z1712⟩,⟨Z2790,Z6414,Z2790,Z2790⟩,⟨Z3684,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4002,(R (R Z7227 u82 82) u94 94),(R (R Z165 u12 12) u36 36)⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨(R u38 Z2034 38),(R Z5988 u94 94),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6648,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4296,(R Z7379 u46 46),(R u79 Z335 79)⟩,⟨Z1291,(R Z5233 u124 124),Z1291,Z1291⟩,⟨Z2401,(R Z6132 u74 74),Z2401,Z2401⟩,⟨(R u127 Z3251 127),Z6790,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4500 u112 112),(R (R Z7549 u24 24) u88 88),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1456,(R Z5412 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2632 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R (R Z6949 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4784,(R Z7710 u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1847 100),(R Z5592 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2826 63),Z6472,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R (R Z7133 u46 46) u74 74),(R u65 Z24 65)⟩,⟨Z948,(R Z4822 u112 112),Z7751,Z948⟩,⟨(R u38 Z1874 38),(R (R Z5821 u106 106) u124 124),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2888,Z6536,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z200 1),Z4130,(R Z7256 u82 82),(R u1 Z200 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5134 u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2105,Z6023,Z2105,Z2105⟩,⟨(R u63 Z3137 63),(R Z6714 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4353 u112 112),(R (R Z7495 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5296 u106 106) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2527 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z6833 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R Z4664 u106 106),(R Z7593 u46 46),Z688⟩,⟨Z1508,Z5453,Z1508,Z1508⟩,⟨(R u100 Z2689 100),(R (R Z6363 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3581,Z6994,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R Z7176 u82 82),(R u1 Z43 1)⟩,⟨Z978,(R Z4888 u106 106),(R Z7791 u46 46),Z978⟩,⟨(R u38 Z1930 38),(R (R Z5859 u107 107) u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,(R Z4184 u124 124),(R (R Z7287 u46 46) u82 82),Z261⟩,⟨(R Z1176 u88 88),Z5193,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2210 u44 44),Z6064,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3199,(R (R Z6744 u46 46) u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),Z4402,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z452 65)⟩,⟨Z1371,(R Z5325 u124 124),Z1371,Z1371⟩,⟨(R u49 Z2543 49),(R Z6206 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z6866,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),(R Z4712 u112 112),(R Z7648 u46 46),(R u15 Z727 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5518,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2750,(R (R (R Z6388 u24 24) u46 46) u88 88),Z2750,Z2750⟩,⟨Z3639,Z7034,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3902,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z118 65)⟩,⟨Z1023,(R Z5071 u124 124),Z7830,Z1023⟩,⟨Z2013,(R Z5959 u74 74),Z2013,Z2013⟩,⟨Z2979,(R Z6614 u46 46),Z2979,Z2979⟩⟩,⟨⟨(R Z298 u102 102),(R Z4248 u124 124),(R (R Z7317 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1273,(R Z5215 u106 106),Z1273,Z1273⟩,⟨Z2342,(R Z6108 u74 74),Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z6762 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4456 u112 112),(R (R Z7532 u24 24) u88 88),(R u15 Z531 15)⟩,⟨(R u32 Z1407 32),Z5360,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2594,Z6244,Z2594,Z2594⟩,⟨Z3460,(R Z6909 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),Z4768,(R Z7689 u94 94),(R u79 Z751 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5571 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),Z6424,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3699,(R Z7067 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z173,(R Z4024 u106 106),(R Z7235 u82 82),Z173⟩,⟨Z1075,Z5099,Z1075,Z1075⟩,⟨(R u38 Z2044 38),Z5994,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3031 63),Z6662,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4302,(R (R Z7399 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1295,(R Z5243 u112 112),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6138 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4508 u124 124),(R (R Z7554 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R Z1471 u31 31),Z5416,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,(R (R (R Z6955 u24 24) u46 46) u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4791,(R Z7715 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1851 100),(R (R Z5639 u107 107) u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2841 127),(R Z6495 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R (R Z7103 u46 46) u74 74),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7142 u74 74),(R u65 Z28 65)⟩,⟨Z960,(R Z4834 u112 112),Z7756,Z960⟩,⟨Z1891,(R (R Z5833 u112 112) u124 124),Z1891,Z1891⟩,⟨Z2906,Z6544,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z221 65),Z4138,(R Z7264 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5165 u106 106),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2128,(R Z6031 u74 74),Z2128,Z2128⟩,⟨(R u127 Z3153 127),Z6721,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4358,(R (R Z7500 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1341,(R Z5303 u112 112),Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z6188 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z6842,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4676 u107 107),Z7631,(R Z695 u46 46)⟩,⟨(R u32 Z1513 32),(R Z5493 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2706 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,Z7006,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R Z7184 u46 46) u82 82),(R u65 Z65 65)⟩,⟨Z985,(R (R Z4899 u112 112) u124 124),(R Z7799 u46 46),Z985⟩,⟨(R u38 Z1937 38),(R Z5872 u124 124),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2952 113),Z6575,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4194,(R Z7291 u82 82),(R u38 Z267 38)⟩,⟨Z1181,Z5200,Z1181,Z1181⟩,⟨(R Z2316 u46 46),Z6076,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3208,(R Z6748 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z469,Z4410,(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),Z469⟩,⟨Z1381,(R Z5333 u106 106),Z1381,Z1381⟩,⟨(R u49 Z2547 49),(R Z6211 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z6873,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z735 15),(R Z4724 u124 124),Z7654,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5528 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2765 38),(R (R Z6394 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3647,(R (R Z7043 u74 74) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z1048,Z5075,Z7840,Z1048⟩,⟨Z2024,Z5968,Z2024,Z2024⟩,⟨Z2990,Z6622,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z305 15),Z4258,(R Z7344 u94 94),(R u15 Z305 15)⟩,⟨Z1282,Z5221,Z1282,Z1282⟩,⟨Z2347,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6767,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R (R Z7539 u24 24) u88 88),(R u79 Z550 79)⟩,⟨(R u76 Z1423 76),(R Z5393 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2598 49),Z6260,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z6920,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),Z4772,(R Z7695 u94 94),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R Z5579 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2804 u102 102),Z6442,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3713,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4034 u112 112),(R (R Z7242 u82 82) u94 94),(R u100 Z177 100)⟩,⟨Z1083,Z5103,Z1083,Z1083⟩,⟨(R Z2055 u36 36),Z5999,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6670,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z360,Z4310,(R (R Z7404 u24 24) u88 88),Z360⟩,⟨Z1299,(R Z5251 u106 106),Z1299,Z1299⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6144 u74 74),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3259 127),(R (R (R Z6802 u24 24) u46 46) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4624 u106 106),(R (R (R Z7562 u24 24) u46 46) u88 88),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R Z5424 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2656,Z6327,Z2656,Z2656⟩,⟨Z3536,Z6968,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4797 u124 124),(R Z7722 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5686,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2850 127),(R Z6504 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R Z7108 u74 74),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R Z7116 u74 74),(R u1 Z9 1)⟩,⟨Z888,(R Z4806 u106 106),(R Z7737 u46 46),Z888⟩,⟨(R u100 Z1860 100),(R (R Z5694 u107 107) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2871,(R (R Z6519 u46 46) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4046,(R Z7248 u82 82),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1094,Z5112,Z1094,Z1094⟩,⟨(R (R Z2080 u102 102) u112 112),Z6008,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3094 u44 44),(R Z6695 u46 46),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z378 u24 24),Z4322,(R Z7449 u46 46),(R Z378 u24 24)⟩,⟨Z1304,(R Z5285 u106 106),Z1304,Z1304⟩,⟨(R u49 Z2511 49),(R Z6159 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),Z6817,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R Z7567 u94 94),(R u79 Z658 79)⟩,⟨(R u32 Z1501 32),Z5431,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2672 u36 36),(R (R Z6350 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3553,Z6979,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R Z7157 u74 74),(R u1 Z36 1)⟩,⟨Z966,Z4878,Z7766,Z966⟩,⟨(R Z1919 u102 102),(R (R (R Z5848 u106 106) u112 112) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2911 u88 88),(R Z6556 u46 46),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4168 u107 107),(R Z7272 u82 82),(R u65 Z233 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5176 u106 106) u124 124),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2135 u107 107),Z6043,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3165 127),Z6730,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4364 u124 124),(R (R Z7505 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1355,(R Z5310 u124 124),Z1355,Z1355⟩,⟨(R u113 Z2536 113),(R Z6196 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z6856,Z3324,Z3324⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4694 u112 112),(R (R Z7639 u46 46) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1525,(R Z5505 u112 112),Z1525,Z1525⟩,⟨(R u113 Z2732 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7018 u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z90 1)⟩,⟨Z1006,Z5058,(R Z7814 u46 46),Z1006⟩,⟨Z1978,Z5927,Z1978,Z1978⟩,⟨Z2961,(R Z6587 u46 46),Z2961,Z2961⟩⟩,⟨⟨Z285,Z4234,(R (R Z7308 u24 24) u88 88),Z285⟩,⟨Z1260,Z5205,Z1260,Z1260⟩,⟨Z2328,Z6090,Z2328,Z2328⟩,⟨Z3217,(R Z6754 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z482 u12 12),Z4424,(R (R Z7523 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1392,(R Z5338 u124 124),Z1392,Z1392⟩,⟨(R u113 Z2568 113),(R Z6222 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3417,(R (R Z6890 u74 74) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),Z4753,Z7671,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5561,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,(R Z6406 u94 94),Z2781,Z2781⟩,⟨Z3672,(R (R (R Z7049 u46 46) u74 74) u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3994,(R Z7220 u82 82),(R Z162 u12 12)⟩,⟨Z1058,(R Z5084 u112 112),Z1058,Z1058⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6640 u46 46),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4284,Z7361,(R u79 Z328 79)⟩,⟨Z1288,(R Z5229 u107 107),Z1288,Z1288⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6127 u74 74) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),Z6777,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4494,(R (R Z7545 u24 24) u88 88),(R u76 Z608 76)⟩,⟨Z1452,(R Z5402 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2622 113),Z6288,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z6943,Z3495,Z3495⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4781,(R (R Z7701 u46 46) u94 94),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u100 Z1801 100),Z5585,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3724,(R (R (R (R Z7091 u24 24) u46 46) u74 74) u88 88),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R (R (R Z7124 u46 46) u74 74) u94 94),(R u65 Z21 65)⟩,⟨Z934,Z4812,Z7746,Z934⟩,⟨(R u100 Z1867 100),(R Z5818 u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2884 u24 24),(R Z6532 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 Z186 100),Z4125,(R (R Z7253 u46 46) u82 82),(R u100 Z186 100)⟩,⟨(R Z1102 u24 24),(R Z5120 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2087,Z6018,Z2087,Z2087⟩,⟨Z3124,Z6706,Z3124,Z3124⟩⟩,⟨⟨Z390,(R Z4348 u107 107),(R (R (R Z7490 u24 24) u88 88) u94 94),Z390⟩,⟨Z1308,(R Z5293 u106 106),Z1308,Z1308⟩,⟨(R u49 Z2524 49),(R Z6172 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z6825 u46 46),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z4652 u106 106) u107 107),(R Z7581 u94 94),Z671⟩,⟨Z1505,Z5442,Z1505,Z1505⟩,⟨(R u100 Z2683 100),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3575,(R (R Z6988 u46 46) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7170 u74 74),(R u1 Z40 1)⟩,⟨Z972,(R (R Z4885 u106 106) u112 112),Z7776,Z972⟩,⟨(R u38 Z1925 38),(R (R Z5853 u107 107) u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2927 49),Z6563,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z4178,(R (R Z7279 u46 46) u82 82),Z247⟩,⟨Z1168,(R (R Z5188 u112 112) u124 124),Z1168,Z1168⟩,⟨Z2156,(R Z6059 u94 94),Z2156,Z2156⟩,⟨Z3186,(R Z6738 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R (R Z7510 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),Z5314,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2540 113),(R Z6202 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3335,Z6861,Z3335,Z3335⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4706,Z7644,(R (R Z722 u74 74) u94 94)⟩,⟨(R u32 Z1619 32),Z5509,(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R u113 Z2743 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z7024,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z115 65)⟩,⟨(R Z1020 u82 82),(R Z5066 u106 106),(R Z7827 u46 46),(R Z1020 u82 82)⟩,⟨Z2004,Z5955,Z2004,Z2004⟩,⟨Z2976,Z6598,Z2976,Z2976⟩⟩,⟨⟨(R Z295 u102 102),(R Z4240 u112 112),(R (R Z7313 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1267,Z5209,Z1267,Z1267⟩,⟨Z2339,(R (R Z6102 u74 74) u82 82),Z2339,Z2339⟩,⟨(R Z3227 u94 94),(R Z6758 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z512,Z4450,(R (R Z7528 u24 24) u88 88),Z512⟩,⟨(R u32 Z1399 32),(R Z5350 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2573 113),(R Z6232 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z6905 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z4765,Z7677,(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),(R (R Z5568 u106 106) u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2792,Z6416,Z2792,Z2792⟩,⟨Z3686,(R Z7058 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4004,(R Z7230 u82 82),(R (R Z166 u12 12) u36 36)⟩,⟨Z1071,Z5088,Z1071,Z1071⟩,⟨Z2038,Z5990,Z2038,Z2038⟩,⟨Z3018,Z6652,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4297 u112 112),Z7387,(R u79 Z340 79)⟩,⟨Z1292,Z5234,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6134 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4502,(R (R Z7550 u24 24) u88 88),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1464,(R (R Z5413 u112 112) u124 124),Z1464,Z1464⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,(R (R Z6950 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z786 79),Z4785,(R Z7711 u94 94),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),(R Z5625 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2834 127),(R Z6479 u46 46),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R (R Z7096 u74 74) u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7134 u74 74),(R u65 Z25 65)⟩,⟨Z949,Z4823,Z7752,Z949⟩,⟨(R u38 Z1875 38),(R (R Z5824 u107 107) u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2896,Z6539,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z201 1),Z4132,(R Z7257 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5135,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2107,Z6026,Z2107,Z2107⟩,⟨(R u63 Z3140 63),Z6715,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z401,(R Z4354 u112 112),(R (R (R Z7497 u24 24) u46 46) u88 88),Z401⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5297 u106 106),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u113 Z2528 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6835 u46 46) u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z692,(R (R Z4668 u106 106) u124 124),Z7596,Z692⟩,⟨Z1510,(R (R Z5490 u106 106) u112 112),Z1510,Z1510⟩,⟨(R u100 Z2692 100),(R (R Z6364 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3589,(R Z6997 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R (R Z7177 u82 82) u94 94),(R u1 Z44 1)⟩,⟨Z979,(R (R Z4890 u107 107) u112 112),(R Z7792 u46 46),Z979⟩,⟨(R u38 Z1931 38),(R Z5863 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2943 113),Z6570,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4186,(R (R Z7288 u46 46) u82 82),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),Z5194,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),Z6066,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3200 u46 46),(R Z6745 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z455 u74 74),Z4404,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z455 u74 74)⟩,⟨Z1375,Z5327,Z1375,Z1375⟩,⟨(R u49 Z2544 49),(R Z6207 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4716 u112 112) u124 124),Z7650,(R u15 Z728 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5520,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2753,(R (R Z6390 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3641,Z7035,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),(R u65 Z126 65)⟩,⟨Z1025,Z5072,Z7831,Z1025⟩,⟨Z2015,(R Z5960 u74 74),Z2015,Z2015⟩,⟨Z2981,(R Z6615 u46 46),Z2981,Z2981⟩⟩,⟨⟨(R Z299 u102 102),Z4250,(R (R Z7318 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1274,(R Z5218 u112 112),Z1274,Z1274⟩,⟨Z2343,(R Z6110 u74 74),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z6763 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4458,(R (R Z7533 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u32 Z1412 32),(R Z5361 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2595 49),Z6248,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z6913 u46 46) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),Z4769,(R Z7690 u94 94),(R u79 Z752 79)⟩,⟨Z1765,(R (R Z5573 u107 107) u112 112),Z1765,Z1765⟩,⟨Z2801,Z6426,Z2801,Z2801⟩,⟨Z3703,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4028 u107 107),(R Z7237 u82 82),(R u100 Z174 100)⟩,⟨Z1076,(R Z5100 u124 124),Z1076,Z1076⟩,⟨(R u38 Z2045 38),Z5995,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),Z6663,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4304,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u79 Z346 79)⟩,⟨Z1296,Z5244,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6139 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R (R Z7555 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1490,(R Z5417 u124 124),Z1490,Z1490⟩,⟨Z2645,Z6311,Z2645,Z2645⟩,⟨Z3524,(R (R Z6956 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4792 u106 106),(R Z7717 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5648 u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2846 127),(R Z6496 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7104 u74 74),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R Z7144 u74 74),(R u65 Z29 65)⟩,⟨Z961,(R Z4836 u124 124),Z7757,Z961⟩,⟨Z1897,(R Z5835 u124 124),Z1897,Z1897⟩,⟨(R Z2907 u88 88),Z6547,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z225 65),Z4142,(R Z7266 u82 82),(R u65 Z225 65)⟩,⟨Z1129,(R Z5168 u112 112),Z1129,Z1129⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6034 u82 82),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3154 127),Z6722,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4360,(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z405 u88 88)⟩,⟨Z1343,Z5304,Z1343,Z1343⟩,⟨(R u113 Z2532 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6844 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4678 u107 107) u112 112),(R Z7633 u94 94),(R Z696 u46 46)⟩,⟨(R u32 Z1514 32),(R (R Z5495 u107 107) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2707 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,Z7008,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7185 u82 82),(R u65 Z68 65)⟩,⟨Z986,(R Z4900 u112 112),Z7801,Z986⟩,⟨(R u38 Z1940 38),Z5875,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2953 113),Z6578,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z4198,(R Z7292 u82 82),Z275⟩,⟨Z1235,(R Z5201 u106 106),Z1235,Z1235⟩,⟨(R Z2318 u46 46),Z6078,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3209,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z477,Z4412,(R (R (R Z7519 u24 24) u88 88) u94 94),Z477⟩,⟨Z1382,(R Z5334 u107 107),Z1382,Z1382⟩,⟨(R u49 Z2548 49),(R Z6212 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z6878 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z739 15),Z4728,Z7659,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5529,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2767 38),(R (R Z6395 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3649,(R (R Z7044 u74 74) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R Z7215 u82 82),(R u65 Z130 65)⟩,⟨Z1051,Z5076,Z7841,Z1051⟩,⟨Z2025,Z5970,Z2025,Z2025⟩,⟨Z2998,Z6623,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z4262,(R Z7346 u94 94),(R u15 Z308 15)⟩,⟨Z1283,Z5222,Z1283,Z1283⟩,⟨Z2384,(R Z6118 u74 74),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z6768 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R (R Z7540 u24 24) u88 88),(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),Z5394,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2606 49),Z6264,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3488,(R Z6928 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z4776,(R Z7696 u94 94),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5581 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2805 u102 102),Z6446,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3716,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4036 u112 112),(R (R (R Z7244 u46 46) u82 82) u94 94),(R u76 Z178 76)⟩,⟨Z1084,Z5107,Z1084,Z1084⟩,⟨(R u100 Z2062 100),Z6002,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3080,Z6672,Z3080,Z3080⟩⟩,⟨⟨Z366,Z4313,(R (R (R Z7407 u24 24) u46 46) u88 88),Z366⟩,⟨Z1300,(R Z5254 u112 112),Z1300,Z1300⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6147 u74 74),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4628 u107 107),(R (R (R Z7563 u24 24) u46 46) u88 88),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R Z5427 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2665,(R Z6334 u46 46),Z2665,Z2665⟩,⟨Z3539,Z6972,Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4798,(R (R Z7727 u46 46) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1856 100),(R (R Z5689 u106 106) u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2852 127),(R Z6508 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,(R Z7109 u74 74),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36342 ok36342)
