import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 134148203708428) (lf 57349)) (node (lf 1826971) (lf 1080971125033140276) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 123157785346106) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 891817740586237988) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133852274697) (lf 3293509) (lf 7453367392674450538516) (lf 40133852274697)) (node (lf 4093992997) (lf 7379382255796850196496) (lf 4093992997) (lf 4093992997)) (node (lf 1053962173398212802) (lf 8265006135112823734324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657386792662171752) (lf 127558314950716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570224147) (lf 3506545) (lf 765703200144965670) (lf 5570224147)) (node (lf 64325255864357) (lf 119856968712216) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 8855401035659521736776) (lf 16443285653) (lf 16443285653)) (node (lf 2039929) (lf 891787497707765768) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 878297595318222876) (lf 101162318266424) (lf 101715094446217)) (node (lf 136902151184537) (lf 8265006121918684200988) (lf 136902151184537) (lf 136902151184537)) (node (lf 1827035) (lf 945830694914506760) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 945830694713180168) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597575) (lf 3522845) (lf 115454895603724) (lf 1597575)) (node (lf 10805813401) (lf 107215269232704) (lf 10805813401) (lf 10805813401)) (node (lf 47833655336967) (lf 119860189937736) (lf 47833655336967) (lf 47833655336967)) (node (lf 13282196226605860044872) (lf 1004400584578973734) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476787339) (lf 3457359) (lf 747687702123823140) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 117657408552976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124504285601153036) (lf 8855446060660679245876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 122608700719172) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 8560118005998136262698) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 8855301930079440338968) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761481) (lf 1135024762163740748) (lf 1761481) (lf 1761481)) (node (lf 17249018089) (lf 6272631650169745866760) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 12080930868) (lf 1098989367538040892) (lf 12550643867)) (node (lf 1126004372998078634) (lf 1134992876326453276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 12818284556) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 81370034634764) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 738671708923527188) (lf 4630814725)) (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 136353267253326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 1004403883382341674) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154239499) (lf 3440987) (lf 828752495416639524) (lf 3154239499)) (node (lf 131954281660560) (lf 963849490866470928) (lf 131954281660560) (lf 131954281660560)) (node (lf 13893181585) (lf 8855364999165921312826) (lf 13893181585) (lf 13893181585)) (node (lf 13724936101522781798452) (lf 1004418179181199434) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 878287698908119056) (lf 9002839868166017318962) (lf 1237015)) (node (lf 135802102669491) (lf 8265123213309972791320) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 8265123247394833252438) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 8560054936911655288840) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 14362001475) (lf 909834884116725828) (lf 51131384569869)) (node (lf 68723839311925) (lf 11677564974) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 14966161420) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 765703198936973324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 8560090972305744085012) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 981902379597906006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646729) (lf 138555109113976) (lf 1646729) (lf 1646729)) (node (lf 7449960527) (lf 1044957721042681906) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3260771) (lf 8560181053094384680996) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 702645109854011416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033618214931) (lf 9150593972437638709312) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 7248535644) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7896026202252887867526) (lf 878300893584719896) (lf 882806686598266936) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 119857237147676) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 14966030399) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 1044909887320457224) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 878301994572759086) (lf 1044946171204436042) (lf 778273)) (node (lf 1564847) (lf 131953475846196) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 122605479362580) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 97863783038988) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 1044942872669356044) (lf 90119)) (node (lf 1564815) (lf 927848737836482614) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 945846088077295652) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277828) (lf 3293511) (lf 9002893894868871446548) (lf 9740205143287027277828)) (node (lf 7315365931) (lf 85771570872336) (lf 7315365931) (lf 7315365931)) (node (lf 8634058124478159274122) (lf 8043681235024925491252) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 891820491177246788) (lf 16175194345) (lf 16175194345))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 882796790993616934) (lf 82814444134824463330082835)) (node (lf 64325524299797) (lf 138548666662936) (lf 64325524299797) (lf 64325524299797)) (node (lf 47834326425623) (lf 9150593976835685220424) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 74774038544392) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780617) (lf 900827138327379996) (lf 891820483057057852) (lf 10805780617)) (node (lf 1116994424628740248) (lf 900805692481929244) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 70925010313249) (lf 122604674056200) (lf 70925010313249) (lf 70925010313249)) (node (lf 909407) (lf 1044909887589253128) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7248510988) (lf 1597587)) (node (lf 10805780625) (lf 1116999922857476160) (lf 10805780625) (lf 10805780625)) (node (lf 98531217785703672605851654) (lf 138551887888456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 1004410480183771174) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 3195219) (lf 765702100633337892) (lf 13624500363)) (node (lf 16040452267) (lf 136349106503696) (lf 16040452267) (lf 16040452267)) (node (lf 43435743043599) (lf 9150449851752004452406) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 1004413780866187334) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 3506557) (lf 1044928579018129450) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 7896107267041817853976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868569) (lf 1080987063388209228) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 7231862342004387381256) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 12483584058) (lf 127550328897596) (lf 12550627467)) (node (lf 35738222026805) (lf 8855401011470265925660) (lf 35738222026805) (lf 35738222026805)) (node (lf 876579) (lf 122608700391436) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 747687700647411724) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 747678906030800916) (lf 11074183301)) (node (lf 3557072901) (lf 119852807847971) (lf 3557072901) (lf 3557072901)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 891817740988891178) (lf 8389501035) (lf 8389501035))) (node (node (lf 5301985295) (lf 3277149) (lf 882795691481989156) (lf 5301985295)) (node (lf 63225878437907) (lf 1134986279256686608) (lf 63225878437907) (lf 63225878437907)) (node (lf 16175079625) (lf 9298276008120105762874) (lf 16175079625) (lf 16175079625)) (node (lf 136905641320629) (lf 111057922941002) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 1044932977064640562) (lf 3691175955)) (node (lf 100617327796375) (lf 9150666008041444212760) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 9298167939321234718810) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 9002812823478508863496) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 15033720928) (lf 1044942872938086468) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1004393986301149204) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 91265639432204) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 828743701471100948) (lf 11208351879)) (node (lf 1035927981531652258) (lf 1008926176385433690) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 7600959373956556062766) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 1004410481391730744) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784716) (lf 3211625) (lf 909817290856939556) (lf 1224996691971784716)) (node (lf 31339638579221) (lf 8855139800492854706200) (lf 31339638579221) (lf 31339638579221)) (node (lf 12470512451469747699730) (lf 927851479636213832) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 127550597431391) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 900827138058944536) (lf 101162318004280) (lf 18143619751945)) (node (lf 66524279119897) (lf 138548935098396) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 1004384089891045384) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852565098911132447113276) (lf 7453367386077380771848) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 981891932828155950) (lf 1044950569250947154) (lf 188431)) (node (lf 96718788228421268288241696) (lf 109963377180726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 81371108990996) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 891813885987192844) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 1044943972181000204) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1135014320695902262) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 119859653066816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 122606553104420) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900803497552822404) (lf 3260747) (lf 909808495837659156) (lf 900803497552822404)) (node (lf 7315169293) (lf 9150287701274697891856) (lf 7315169293) (lf 7315169293)) (node (lf 59929625469003) (lf 981883680853688372) (lf 59929625469003) (lf 59929625469003)) (node (lf 2105585) (lf 945863680263340100) (lf 2105585) (lf 2105585))) (node (node (lf 12013723795) (lf 3252619) (lf 882796793678037030) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 8264952076524132401176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248573974) (lf 9298276015816687157320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 6789068426640514777096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 981870486713819164) (lf 1044942872669356092) (lf 1269787)) (node (lf 33539064487979) (lf 9150485866255372320796) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1098953083654496264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 747678904554258444) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 134148204101644) (lf 1409359877)) (node (lf 15100813457) (lf 927851479636181059) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 15033172044) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227))) (node (node (lf 5167521805) (lf 3342675) (lf 8560054952304818077732) (lf 5167521805)) (node (lf 8781505959233624260750) (lf 900799095412162576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339913230) (lf 7379562422871689527354) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 122608834805830) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 3408255) (lf 8560172049193664806954) (lf 10537345173)) (node (lf 1499191) (lf 927825091357147160) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 1135039055815114828) (lf 2040009) (lf 2040009)) (node (lf 8389615675) (lf 8560027915313891016712) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 13422362659) (lf 1099005860212703292) (lf 1286173)) (node (lf 4094124085) (lf 9150593952646429409308) (lf 4094124085) (lf 4094124085)) (node (lf 1990885) (lf 122609640030220) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 882795691481792524) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3309875) (lf 7231889370199221420052) (lf 1105927)) (node (lf 98967120789636) (lf 131954482479180) (lf 98967120789636) (lf 98967120789636)) (node (lf 13490512009) (lf 131956025983066) (lf 13490512009) (lf 13490512009)) (node (lf 7584194637) (lf 1044957720505810986) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892722831) (lf 3408225) (lf 90167201726500) (lf 13892722831)) (node (lf 102816619602099) (lf 8265123208911926280208) (lf 102816619602099) (lf 102816619602099)) (node (lf 131956429406408) (lf 9150485886046581620800) (lf 131956429406408) (lf 131956429406408)) (node (lf 16980582645) (lf 115455097012306) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 963877532305375248) (lf 882803390747803698) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 98966515908636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 9298276029010826690656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084797) (lf 828737104401334280) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87971467575444) (lf 16107724912) (lf 8560199086184591867974) (lf 87971467575444)) (node (lf 1564735) (lf 102266661453876) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 122605479100436) (lf 7047258149) (lf 7047258149)) (node (lf 9482761497348356702400) (lf 882798990016725004) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 891794094777925652) (lf 13356032135)) (node (lf 1400875) (lf 1117015865977405536) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 9298239972726016966702) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 107764957872188) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 3178861) (lf 8560235096289913225252) (lf 1187983)) (node (lf 64325524299827) (lf 98966247473176) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728709) (lf 1080973869248512072) (lf 1728709) (lf 1728709)) (node (lf 16712130791) (lf 134148204101727) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598996) (lf 963859940656201752) (lf 882806689282687032) (lf 10330428900450345598996)) (node (lf 101717107974297) (lf 8264952078723155656732) (lf 101717107974297) (lf 101717107974297)) (node (lf 12839492372788972978204) (lf 1004403881100640264) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 140754468946164) (lf 9002893888271801679880) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1319067) (lf 878304193998700596) (lf 134148204101724) (lf 1319067)) (node (lf 17248559289) (lf 131953610063926) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 860280998322323492) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 101162317971468) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 111056849027084) (lf 1335429)) (node (lf 6509830169) (lf 981891933633462330) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 138551351017536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 90167202013220) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885787659) (lf 3490125) (lf 1044916484659019796) (lf 2885787659)) (node (lf 1351139265865924620) (lf 105562780467216) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51132458639373) (lf 8855364995867386429492) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 1044942878508122180) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3449251) (lf 801734199408476202) (lf 14161436819)) (node (lf 99517816152213) (lf 9150404799263056248856) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430036119) (lf 1080977167783411788) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 666607517815701512) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959644171) (lf 1116999920441557020) (lf 1044943972181000252) (lf 3959644171)) (node (lf 138001260109995) (lf 981870486714155036) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 122606552645644) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 81367887151116) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 7231862348601457147924) (lf 2483134469)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 117661569302606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 122606687453222) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973579) (lf 3490135) (lf 7305712384087305895972) (lf 1140973579)) (node (lf 16174817425) (lf 8855337954478412857360) (lf 16174817425) (lf 16174817425)) (node (lf 16040714439) (lf 8265042167208377647162) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250681444) (lf 122608834936902) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312389) (lf 109964249595939) (lf 93465736871978) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 1134990677303197720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867253129368) (lf 8855401038958056620110) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599027) (lf 6789167505832317108232) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 1335372) (lf 891820484533469252) (lf 51129505521677)) (node (lf 8389107771) (lf 98967723868206) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 127556167467020) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 90166127788044) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 9002776801278559600660) (lf 4764803079)) (node (lf 1026919682161262724) (lf 963883583041880142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 136354475212896) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 122607492366386) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 3514795) (lf 8560172045895129923620) (lf 13892706439)) (node (lf 133603213615283) (lf 6420169582758764707864) (lf 133603213615283) (lf 133603213615283)) (node (lf 1080987069697294480) (lf 1135012667535753280) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712114357) (lf 115455969452114) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 878287699444989976) (lf 97863783383090) (lf 14429642899)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 122606687084582) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 882780298319200264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10738704532) (lf 16644595832) (lf 9003056051943247773766) (lf 10738704532)) (node (lf 516143) (lf 113261777895476) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 909808494965243924) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1098971775351734284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338247) (lf 3178821) (lf 1044916484390223892) (lf 40133315338247)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291179273090748661770) (lf 7379562419573154644020) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 122608834625596) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3408241) (lf 1098968476817260580) (lf 1543675923)) (node (lf 33538930286629) (lf 109961363914776) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443400341) (lf 8043708267617806041160) (lf 16443400341) (lf 16443400341)) (node (lf 16577781975) (lf 765686706262343688) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 1116999920173121560) (lf 9002902921859335503928) (lf 101715094462613)) (node (lf 136901614297241) (lf 9150422815860589019164) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 891817738707189768) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 9002902895471056437256) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 927848737702264884) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 109963645616186) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1004403882979688484) (lf 16040927463) (lf 16040927463)) (node (lf 3408145) (lf 115454224334860) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3522835) (lf 891820483057057804) (lf 90117)) (node (lf 1237135) (lf 878304194132918326) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 131953878499386) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1004411579561197604) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 882786896999645204) (lf 79791760533807327459983364)) (node (lf 2885984269) (lf 684626313297985552) (lf 2885984269) (lf 2885984269)) (node (lf 981897982089117834) (lf 8855301945472603127860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723052) (lf 14966161468) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422773267) (lf 3539313) (lf 828753594928267302) (lf 3422773267)) (node (lf 64325255864341) (lf 123155503644696) (lf 64325255864341) (lf 64325255864341)) (node (lf 134154513055892) (lf 8265123239698251857992) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528440393833) (lf 909801896485683208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876937) (lf 878300893853155356) (lf 1098979471933538360) (lf 10268876937)) (node (lf 864792845495992472) (lf 8855301932278463594524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827031) (lf 1004418174752014344) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 1044909887320719368) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204363) (lf 3359007) (lf 1044950569250865164) (lf 1204363)) (node (lf 10805813393) (lf 927847087293972544) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990151) (lf 123158724870216) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028488) (lf 1004403883113906214) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3490127) (lf 747687704271306788) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 119856431841296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124504285601103884) (lf 9298167918430513791028) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 828755797172748330) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 9150449835259330035736) (lf 134702322458773) (lf 134702322458773)) (node (lf 2040023) (lf 1008926169741606988) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 6567779555349635563528) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 13087703092) (lf 115454895603772) (lf 14698127515)) (node (lf 1126004372998078618) (lf 7896134290838605381660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843843) (lf 6375833612) (lf 843843) (lf 843843)) (node (lf 2023615) (lf 1044916484389896204) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 8560027921910960783380) (lf 10000343173)) (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 138552290541646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 882810541734133802) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3539291) (lf 8560118002699601379364) (lf 5301723147)) (node (lf 16107700368) (lf 1008885487811264528) (lf 16107700368) (lf 16107700368)) (node (lf 16175079631) (lf 8855419042361449857082) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250566708) (lf 111057050501194) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910035) (lf 10939924496) (lf 882803388063383602) (lf 1677910035)) (node (lf 101717107859607) (lf 8855419023669752184856) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 8855419057754612645974) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 765686710691774472) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 9002920942854914785348) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 113261375242286) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 134148203995148) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 828753594659684364) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 801722104780570644) (lf 10134560903)) (node (lf 100617059360903) (lf 1008923977362178134) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012041) (lf 7379508373079091216430) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 105015306715186) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3309923) (lf 891802893421166628) (lf 18143082815497)) (node (lf 1482805) (lf 7895909108658213191704) (lf 1482805) (lf 1482805)) (node (lf 63228026183699) (lf 9298167925027583557696) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 14966161500) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 878301993096364056) (lf 891813885987225656) (lf 1253401)) (node (lf 66524279136281) (lf 123155772080156) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 127558314950719) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 74774038937608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 878304193596047406) (lf 111057922916426) (lf 221207)) (node (lf 1581121) (lf 136351522422836) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1044916484390510612) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 1098976173398310924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 107759387836428) (lf 155655)) (node (lf 8191210140627507527822) (lf 963877534855512118) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 55530505183301) (lf 12885524544) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 1004418176631062564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 684626317392527492) (lf 3342663) (lf 8560181044298291658772) (lf 684626317392527492)) (node (lf 7315218445) (lf 7084252365015470014480) (lf 7315218445) (lf 7315218445)) (node (lf 51132458688581) (lf 8265042163909842763828) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 1004411581708681284) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 3277173) (lf 91265639612454) (lf 10134659219)) (node (lf 64324987297813) (lf 7379481339386699038744) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 9298167929425630068808) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 113643749955258445950943288) (lf 1098953083653816328) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458905) (lf 107212853313564) (lf 909834881834975292) (lf 12416458905)) (node (lf 1116998273120780440) (lf 8043681221830785957916) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585337444088922204) (lf 1044957718224109576) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 9003056017858387312648) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 134148203970572) (lf 7158066364012550996100)) (node (lf 12953329817) (lf 109956263641123) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 13825065036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 1004411579695415334) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1140957189) (lf 3227987) (lf 7231889378995314442276) (lf 1140957189)) (node (lf 11745419407) (lf 138548129792016) (lf 11745419407) (lf 11745419407)) (node (lf 61028197523471) (lf 900819986133090358) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 3539325) (lf 93465736609834) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 8855337958876459368472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843401) (lf 1117015860944044108) (lf 1843401) (lf 1843401)) (node (lf 8389615731) (lf 7305649318299359805448) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 13087752250) (lf 7248511036) (lf 14698111115)) (node (lf 4362575931) (lf 9298122869240100470812) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 122608834625548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 765702099425329164) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 747678909252026388) (lf 13221666949)) (node (lf 6778429477) (lf 119859854393420) (lf 6778429477) (lf 6778429477)) (node (lf 128106595147973) (lf 136353804124246) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 1004411579963850794) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731956875) (lf 3342685) (lf 909817289648865316) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 7896134284241535614992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101141137) (lf 900825483691229248) (lf 15101141137) (lf 15101141137)) (node (lf 16980549875) (lf 122609103372362) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838659603) (lf 900827137522073616) (lf 97863783120946) (lf 5838659603)) (node (lf 135801968418983) (lf 9298239960631389061144) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 9298276025712291807322) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 828737102253850632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 15033172035) (lf 9003056050843736145988) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 136351119769646) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1004396185324437524) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 91266713174028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 828743702544842772) (lf 13355835527)) (node (lf 1035923583015338118) (lf 1080983770423492698) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43435877294091) (lf 8265042160611307880494) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 3260777) (lf 909817291930681380) (lf 1224996691971784712)) (node (lf 64325255864371) (lf 9150287705672744402968) (lf 64325255864371) (lf 64325255864371)) (node (lf 12470512453668770955282) (lf 963880277192048712) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 127558314983528) (lf 8121147447) (lf 8121147447))) (node (node (lf 31338296188949) (lf 89620398833688) (lf 1098979471933276216) (lf 31338296188949)) (node (lf 66524816023577) (lf 7084360458003596869660) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718491165) (lf 860277697908342792) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 882780299929878536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 1008913530592428078) (lf 115455969427538) (lf 778263)) (node (lf 11806492703664705601568) (lf 12214435894) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099005867796758692) (lf 122605479493652) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211529) (lf 909828284765110284) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 108858899480588) (lf 1106053)) (node (lf 6509830173) (lf 102265520750650) (lf 6509830173) (lf 6509830173)) (node (lf 11953940559313576148996) (lf 123158187999296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642341) (lf 1044940127917113380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900803498022609030) (lf 3293515) (lf 945837292856688660) (lf 900803498022609030)) (node (lf 7315365901) (lf 98965710602256) (lf 7315365901) (lf 7315365901)) (node (lf 51132458688525) (lf 1008905279020564532) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 1004418178778546244) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3375481) (lf 91266713616422) (lf 14161207443)) (node (lf 101716973740197) (lf 8855247886883911794712) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 963883575726948428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710125199416) (lf 666607515668217864) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 981891931620196380) (lf 107759387836476) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 9298059818845317169180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585337444088922144) (lf 81370235961356) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 765693303332175884) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 6567779561946705330196) (lf 2483101701)) (node (lf 15101075617) (lf 927851487487967304) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 16107044940) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 91265841201190) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167620109) (lf 3359063) (lf 765702103854563364) (lf 5167620109)) (node (lf 12953444497) (lf 7896107262643771342864) (lf 12953444497) (lf 12953444497)) (node (lf 13893198023) (lf 864793388137316410) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 1044957722384859206) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 3441023) (lf 882798992701292586) (lf 99516071190661)) (node (lf 31339772796967) (lf 981868287690899480) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646745) (lf 1135043453861691468) (lf 1646745) (lf 1646745)) (node (lf 8255332411) (lf 738665112927502344) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069845) (lf 13423108168) (lf 134148204101692) (lf 51129237069845)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 6174531596) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 891802890870751244) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1006706695) (lf 3391797) (lf 7453250299084138692628) (lf 1006706695)) (node (lf 125356406513826) (lf 136352529055820) (lf 125356406513826) (lf 125356406513826)) (node (lf 15638012103) (lf 136354072559706) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 122606955888682) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 3440993) (lf 1098968476816998436) (lf 11745222795)) (node (lf 100617462112403) (lf 9150593946049359642640) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159128375440) (lf 9298059838636526469184) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104933028021) (lf 122609640112210) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282175639) (lf 981891930814890000) (lf 9002893911361545863218) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 9298276037806919712880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889558125) (lf 8560117987306438590472) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87971467575444) (lf 16643981347) (lf 1044943972181180486) (lf 87971467575444)) (node (lf 532543) (lf 105565196386356) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1004410478975811604) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 891806189405683724) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 909808493555843092) (lf 7305658333200028598407)) (node (lf 3959808043) (lf 1135030264486920288) (lf 3959808043) (lf 3959808043)) (node (lf 58829174300683) (lf 8264961099116549947444) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 107758515421244) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187977) (lf 3211631) (lf 9002956954059747770404) (lf 1187977)) (node (lf 29140480991253) (lf 100065759117336) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007251) (lf 1117002666804346952) (lf 2007251) (lf 2007251)) (node (lf 16712130775) (lf 134155384815724) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428896601853558792) (lf 963877532842246168) (lf 9002893914660080746552) (lf 10330428896601853558792)) (node (lf 136901614297269) (lf 9297969746852769595420) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492374438441746460) (lf 122604673794056) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17181942010) (lf 7453376393276635529224) (lf 17181942010) (lf 17181942010))) (node (node (lf 1319063) (lf 878307492533633076) (lf 1099005860212736104) (lf 1319063)) (node (lf 17248559265) (lf 136351656640566) (lf 17248559265) (lf 17248559265)) (node (lf 7047274567) (lf 1004396186398179364) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 1098979471933243404) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1044946171204288524) (lf 1597573)) (node (lf 4362346513) (lf 1116999922454822970) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 13422395464) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 122606553235492) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3359055) (lf 9003056024455457079316) (lf 5033271307)) (node (lf 1351139265865875468) (lf 109960827043856) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 59928551661581) (lf 8855401024664405458996) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 1044957722250641476) (lf 8255332403) (lf 8255332403))) (node (node (lf 1220629) (lf 3473785) (lf 828755793951522858) (lf 1220629)) (node (lf 134702322573477) (lf 8855274908481676066840) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1117005965339246668) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018101) (lf 8559955857719852957704) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 108858899480636) (lf 6107389979)) (node (lf 138001260109979) (lf 1008892084881031196) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 105014500835340) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 882786895388639244) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7305649324896429572116) (lf 4630618117)) (node (lf 352291) (lf 1080973869248479267) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 119860592590926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 1098969576328912934) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973575) (lf 3539287) (lf 801730899799851044) (lf 1140973575)) (node (lf 12886327440) (lf 9150485859658302554128) (lf 12886327440) (lf 12886327440)) (node (lf 8781650092016033906830) (lf 8855337977568157040698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 1098987168514957382) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12147990677) (lf 113262784528419) (lf 1044928579286925354) (lf 12147990677)) (node (lf 93696104730988573316399126) (lf 7896134288639582126104) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 765686707470549000) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 1597516) (lf 891820485607211076) (lf 33537050976269)) (node (lf 68723570860061) (lf 100067235512366) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 127558314950668) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1044925280483049484) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 801722101559345172) (lf 2617368583)) (node (lf 1368103) (lf 981897981551394894) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 138553498501216) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 1004411580500721714) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 3539297) (lf 882795694166409252) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 6641530511643681980440) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131956429357200) (lf 8855401031261475225664) (lf 131956429357200) (lf 131956429357200)) (node (lf 16980549861) (lf 122609640243282) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 10939990040) (lf 1098976173398655026) (lf 12282159239)) (node (lf 31339772813337) (lf 10469605404) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 122608834625599) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 891787497708158984) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 16912769148) (lf 1098987168515063878) (lf 270363)) (node (lf 1581247) (lf 117659824472116) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1004413777510744084) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 97860561813516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209159) (lf 3195205) (lf 81371108704276) (lf 40133852209159)) (node (lf 1053937981793255562) (lf 5756068777307456864272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233316286277107722) (lf 864790089602433076) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 122609640030268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 3441009) (lf 1044925280752042020) (lf 1812111379)) (node (lf 33538930286613) (lf 10201169944) (lf 33538930286613) (lf 33538930286613)) (node (lf 2007237) (lf 8265069196502723313736) (lf 2007237) (lf 2007237)) (node (lf 16577781943) (lf 828737101985054728) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 1135014318682636312) (lf 909828285973217336) (lf 101715094462601)) (node (lf 106115288703129) (lf 9297996768450533867548) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 1004411577682149384) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 909801897694150664) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 963877534721294388) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 12482871354) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 122606552842276) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 6174507020) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 909834881834975244) (lf 155653)) (node (lf 1564823) (lf 900827140072210486) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 136351925076026) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 909832139095752740) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 8560172037099036901396) (lf 9740205138888510980100)) (node (lf 7315218469) (lf 8264825971336519286800) (lf 7315218469) (lf 7315218469)) (node (lf 1053955576127045770) (lf 9298023803242437673012) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723048) (lf 134148203995196) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570256915) (lf 3424627) (lf 7231952430489609371686) (lf 5570256915)) (node (lf 33538661720085) (lf 131951596797976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8855419050058031251528) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 74772964802568) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393365) (lf 878301993364799516) (lf 1044936275868319800) (lf 12416393365)) (node (lf 1116998273120780468) (lf 9150449837458353291292) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827023) (lf 105012488011784) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 74774039199752) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3440927) (lf 115455969345548) (lf 1335435)) (node (lf 12953329821) (lf 981890282822516800) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768226848834) (lf 131954818023496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052579048063176) (lf 105014501015590) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 3539279) (lf 747687705345048612) (lf 11476885643)) (node (lf 11745452199) (lf 123154966773776) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 864791189114060854) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 882798990016872490) (lf 10182836929063844724740)) (node (lf 828761849185206420) (lf 900803493458673688) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761433) (lf 1117012562409111628) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 6789140484234552836104) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627475) (lf 12215148598) (lf 1044950569250865212) (lf 12550627475)) (node (lf 1126004372998013082) (lf 8043708243428550230044) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843811) (lf 14965768204) (lf 843811) (lf 843811)) (node (lf 1958111) (lf 81371108376588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 738671709997269012) (lf 11074084997)) (node (lf 1466531) (lf 113262784528460) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 119861129461846) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 882798991828877354) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3178845) (lf 828752498637864996) (lf 3154239495)) (node (lf 1466419) (lf 1080943082922934288) (lf 1466419) (lf 1466419)) (node (lf 15101190289) (lf 9298140900131284402234) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 122609103241290) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 13087408144) (lf 909824986230259762) (lf 3691192343)) (node (lf 135802102669479) (lf 8855446045267516456984) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 801715504489578504) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 14631067738) (lf 1044942872669552708) (lf 85837127537679366701088780)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 134155384815628) (lf 1597603) (lf 1597603)) (node (lf 17249050817) (lf 91263491948556) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 9002812830075578630164) (lf 11208302727)) (node (lf 127005875364007) (lf 1117010368419266646) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 8855274920576303972398) (lf 15638012041) (lf 15638012041)) (node (lf 110620845065368920025317422) (lf 122607492759602) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10035172900632860393480) (lf 3342691) (lf 9002902910864219226148) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 8043483061248158040088) (lf 33538930286643) (lf 33538930286643)) (node (lf 12470512453668972421186) (lf 9150666030031676768320) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 134155384815708) (lf 8121147507) (lf 8121147507))) (node (node (lf 13745439023113) (lf 878304192119652376) (lf 101161244262456) (lf 13745439023113)) (node (lf 35737953542169) (lf 131951865233436) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057741) (lf 122604673400840) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658288700) (lf 1098953083654209544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 107214061273134) (lf 1044946171472969802) (lf 221199)) (node (lf 11806208975238779568160) (lf 138550545711156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 1044957719029415956) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 101159096745996) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 1098986069003108364) (lf 155659)) (node (lf 2214830105) (lf 981891933365026870) (lf 2214830105) (lf 2214830105)) (node (lf 11953940561512800755778) (lf 113262583201856) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 105014367060004) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 3162443) (lf 9002902902068126203924) (lf 7379382255801213173892)) (node (lf 4093943821) (lf 7379400270195359711248) (lf 4093943821) (lf 4093943821)) (node (lf 59928551710789) (lf 8855337974269622157364) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952553) (lf 909834883244310596) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 3309941) (lf 1044926379994873894) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 8855220865286147522584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 9150666034429723279432) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515448) (lf 6051198663690790535176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393353) (lf 927848736091652124) (lf 945863679390810172) (lf 12416393353)) (node (lf 1116998273120764056) (lf 8265042150715703230492) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1585320401457348640) (lf 105012488142856) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 1098953083654602760) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3178789) (lf 127550597431308) (lf 1089541)) (node (lf 15100813465) (lf 109964249628744) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768159698950) (lf 14362001484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465800) (lf 1004413778718703654) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1946296333) (lf 3277139) (lf 7305676355290286866468) (lf 1946296333)) (node (lf 16040452263) (lf 7379508356586416799760) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339946054) (lf 7896107283534492270646) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925139) (lf 3359103) (lf 1098971775351881770) (lf 12147925139)) (node (lf 1098977826827436180) (lf 9150485864056349065240) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2040033) (lf 1135030259721961548) (lf 2040033) (lf 2040033)) (node (lf 8389615723) (lf 7453223270889304653832) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 12886237248) (lf 134148203970620) (lf 14698373275)) (node (lf 35738222026781) (lf 8265123215508996046876) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 122609103093772) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 828752495148040204) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 123156241842252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514274869385) (lf 138552827412566) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 1004418177033715754) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 3318163) (lf 90166127984676) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 8855401004873196158992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174882961) (lf 8265042170506912530496) (lf 16174882961) (lf 16174882961)) (node (lf 16443662517) (lf 1098989367538212938) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838921751) (lf 107212048007184) (lf 1098976173398392882) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9298275989428408090648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 9150666047623862812768) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 15033983072) (lf 1098986069003436100) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 138550143057966) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 1004400583371014164) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 828755793682972684) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 1035927981061849222) (lf 1117012567442522202) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 9150485876150976970798) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 1004418177973239864) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971768328) (lf 3309929) (lf 9002920925262728740900) (lf 1224996691971768328)) (node (lf 33538661834789) (lf 9297861658262689251352) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698602707) (lf 981894675969966152) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 1099005860212703327) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 107212584878104) (lf 7453367412465659838520) (lf 31337759285257)) (node (lf 11511308765289750364184) (lf 7379508363183486566428) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12839492374438441861196) (lf 1004393985495842824) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 140754468946164) (lf 8560172030501967134728) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 778255) (lf 1135014320159031342) (lf 1098993765584830546) (lf 778255)) (node (lf 11806492703664705568800) (lf 117659958689846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1099000914557960212) (lf 1892455) (lf 1892455)) (node (lf 3260681) (lf 101161244229644) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 1098987168514752524) (lf 1138821)) (node (lf 2214797329) (lf 107214866579514) (lf 2214797329) (lf 2214797329)) (node (lf 11953940561512599404548) (lf 131954281152576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500738633) (lf 1044957720103157796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 900803498022609028) (lf 3342667) (lf 1044916484390486036) (lf 900803498022609028)) (node (lf 1351139265865924644) (lf 100065222246416) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 59928551710733) (lf 1135006070465986612) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 107758515617860) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3408249) (lf 1098969576329019430) (lf 12013756563)) (node (lf 101716973740181) (lf 7084369463003828371480) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134471) (lf 981897974504865868) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 7231790284410349322248) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107144219) (lf 1008913529384468508) (lf 1098986069003108412) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 927827290380402716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105569) (lf 122605478772748) (lf 2105569) (lf 2105569)) (node (lf 2105535) (lf 801722100888010764) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 6789140490831622602772) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 963880284506996808) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7896134315035445444742) (lf 16643981388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 122606687322150) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 6789203550022498926628) (lf 81000833945388945089052676)) (node (lf 16174817455) (lf 8043681215233716191248) (lf 16174817455) (lf 16174817455)) (node (lf 16040714443) (lf 8855301948771138011194) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867123) (lf 108864469827654) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268876933) (lf 3506559) (lf 8560181056392919564330) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 1008889885857775640) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2039961) (lf 8043744299713359953998) (lf 2039961) (lf 2039961)) (node (lf 8255266907) (lf 9002749773083725561864) (lf 8255266907) (lf 8255266907))) (node (node (lf 33537319477269) (lf 13422362691) (lf 7453376426261984362564) (lf 33537319477269)) (node (lf 68723570860085) (lf 9150666010240467468316) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 6376095756) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 909817289648668684) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 765693306687799316) (lf 1543577607)) (node (lf 125355399856260) (lf 138546787221539) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512009) (lf 138553095848026) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 1098971775352168490) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706443) (lf 3473761) (lf 7305793448880598712356) (lf 13892706443)) (node (lf 133602945179827) (lf 9298275985030361579536) (lf 133602945179827) (lf 133602945179827)) (node (lf 131955221397648) (lf 1080969471202000960) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712114405) (lf 1044950569250971730) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1135014318145765392) (lf 9002902918560800620594) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 102265050841116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 122605479125012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 70926889558109) (lf 828737105475076104) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10738704538) (lf 16644333688) (lf 108858899660870) (lf 10738704538)) (node (lf 516155) (lf 109963242962996) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 891794096455729172) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1044928579017981964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3522881) (lf 945837291111677972) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1117024662070427760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918146) (lf 7084387492795500675124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 122608700391484) (lf 16040714415) (lf 16040714415))) (node (node (lf 1319057) (lf 3285391) (lf 1044925280483508260) (lf 1319057)) (node (lf 64324987412517) (lf 102264782405656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728661) (lf 1135017065582264392) (lf 1728661) (lf 1728661)) (node (lf 16712130743) (lf 666607512983797768) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598984) (lf 981891931351760920) (lf 891813887463702584) (lf 10330428900450345598984)) (node (lf 106115288719513) (lf 7084387479601361141788) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 882810539452432392) (lf 1826911) (lf 1826911)) (node (lf 16980590836) (lf 891787499184635912) (lf 16980590836) (lf 16980590836))) (node (node (lf 1319055) (lf 900827139937992756) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 138550679928886) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 860285396368900132) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 107756703416332) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 111057922768908) (lf 1138823)) (node (lf 6509830161) (lf 1135014320964337722) (lf 6509830161) (lf 6509830161)) (node (lf 47834058006599) (lf 113263120072776) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 1098968476817285156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885804043) (lf 3408207) (lf 1098959680724369428) (lf 2885804043)) (node (lf 1433647) (lf 9664299024) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 8265123228703135580212) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 107764958199876) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496403) (lf 3506553) (lf 7231952432688632627242) (lf 15944596496403)) (node (lf 101716973625493) (lf 864774696439644184) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 981902372551442508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 666607518889443336) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 11678277678) (lf 111056849027132) (lf 10537361555)) (node (lf 138001260044443) (lf 1080949679992700956) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 122606686879756) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 891794094777597964) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 7453223277486374420500) (lf 2483200005)) (node (lf 417827) (lf 1080973869248479299) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 123159127523406) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1099000915765919782) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3359067) (lf 8560090981101837107236) (lf 3154255887)) (node (lf 16107700398) (lf 9298059812248247402512) (lf 16107700398) (lf 16107700398)) (node (lf 15101190345) (lf 9298059835337991585850) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 1099000917913403462) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147925125) (lf 138551552344099) (lf 1098971775352274986) (lf 12147925125)) (node (lf 101717107957927) (lf 8043708241229526974488) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7231889363602151653384) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 13825761358) (lf 9002902928456405270596) (lf 51129237020685)) (node (lf 4362575925) (lf 102266258800686) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 12818677772) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 90167201529868) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 7231925398996240449556) (lf 4764917767)) (node (lf 10846928735012479320070) (lf 1008919579315667022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 136355548954736) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 9002893903664964468772) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 7084252369413516525592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 8855419045659984740416) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1099000918718709842) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 13087473688) (lf 9003056040948131495986) (lf 14429642887)) (node (lf 66524279136309) (lf 113260167282716) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 122609103093823) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 909801896486076424) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 16913031292) (lf 945866978596896842) (lf 270359)) (node (lf 1564859) (lf 119858847760436) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004418175557320724) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 882803388063301644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 1098959680723976212) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 83572547584016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291233317385788735498) (lf 7600923348458071916596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 6376095804) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422724115) (lf 3457393) (lf 9003056033251550101540) (lf 3422724115)) (node (lf 64325524332597) (lf 113259898847256) (lf 64325524332597) (lf 64325524332597)) (node (lf 1613973) (lf 8043744296414825070664) (lf 1613973) (lf 1613973)) (node (lf 16577650871) (lf 74770817318920) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 10940022812) (lf 909828287046959160) (lf 10268893321)) (node (lf 136902151184565) (lf 7379562406379015110684) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 909832137216704520) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 8560199052099731406856) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 981891933230809140) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 113262180548666) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 882810541331480612) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 127550328635404) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 107758314094604) (lf 286725)) (node (lf 1826967) (lf 107214598144054) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 138550948364346) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 909817291058266148) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 3260743) (lf 882786898073387028) (lf 9740205143286557491204)) (node (lf 4093992973) (lf 9150269686876188377104) (lf 4093992973) (lf 4093992973)) (node (lf 1053962173196812426) (lf 900818886621462580) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200706664) (lf 134155384815676) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570453523) (lf 3178869) (lf 828753598149492774) (lf 5570453523)) (node (lf 64325524299813) (lf 136349643374616) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003847) (lf 9298140907827865796680) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 1044909887320064008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349897) (lf 878304192388087836) (lf 1098979471933669432) (lf 101715631349897)) (node (lf 9150449853405433594008) (lf 9298023790048298139676) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1843297) (lf 74773166784520) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 1098953083654471688) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3473695) (lf 127550328897548) (lf 1597579)) (node (lf 15100813469) (lf 1008911880586788928) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 136352864600136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465828) (lf 122606687060006) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624369291) (lf 3162451) (lf 6789167521225479897124) (lf 13624369291)) (node (lf 11745452175) (lf 131951059927056) (lf 11745452175) (lf 11745452175)) (node (lf 61028197556295) (lf 8855301946572114755638) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 909835989198389318) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 93464662868010) (lf 10182836931262867980292)) (node (lf 1098979476296319140) (lf 7600959361861928157208) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950551) (lf 1135026961187029068) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 738665109706276872) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111123) (lf 13087719478) (lf 115455969345596) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 107758515421196) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1098959680723648524) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3522861) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 1351717) (lf 117660831105100) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 123159664394326) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764498567338) (lf 1004410480452206634) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301723143) (lf 3244381) (lf 9002839860469435924516) (lf 5301723143)) (node (lf 32439284424723) (lf 1116971880478769168) (lf 32439284424723) (lf 32439284424723)) (node (lf 16174932113) (lf 9298167921729048674362) (lf 16174932113) (lf 16174932113)) (node (lf 16712114419) (lf 1044957722653294666) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838675991) (lf 878300893047848976) (lf 97862709379122) (lf 5838675991)) (node (lf 135802102669463) (lf 9150593950447406153752) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 801715507710803976) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 107759388033092) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 123156980039726) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 747678908379611156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 882796790993436684) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 828743699323617300) (lf 13355786375)) (node (lf 819750800901554310) (lf 1135024766928781398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 900815588086579246) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 122607895019576) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 3178857) (lf 7748542328248197529636) (lf 1224988445433233416)) (node (lf 31339638579237) (lf 8264843990133075312664) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470404365078690807826) (lf 9298239982621621616704) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 127556167499880) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759301653) (lf 878307490654584856) (lf 1044936275599523896) (lf 31337759301653)) (node (lf 66524816023605) (lf 136349911810076) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555702301) (lf 666607518017028104) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 963877534318641198) (lf 1098989367538319434) (lf 778267)) (node (lf 11806492703664705601592) (lf 105565330604086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 105013293449236) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 882806686598234124) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 108857825738764) (lf 286739)) (node (lf 2214830097) (lf 1008913531129298998) (lf 2214830097) (lf 2214830097)) (node (lf 11953832472922519257092) (lf 117660629778496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642343) (lf 90166329573412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3244363) (lf 909808494763917332) (lf 900799099506311300)) (node (lf 7315365925) (lf 8264843985735028801552) (lf 7315365925) (lf 7315365925)) (node (lf 42336231399437) (lf 9298059832039456702516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974505) (lf 1004413780731969604) (lf 1974505) (lf 1974505))) (node (node (lf 12013707411) (lf 3342709) (lf 91266713354278) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 810731500911099928) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672278) (lf 9298239987019668127816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872496543863466164280) (lf 6567707497755597504520) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 963877533110681628) (lf 107758314094652) (lf 6789122479188201341064)) (node (lf 1531963) (lf 8855337961075482624028) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 74774039224328) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 738671705165299724) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3195173) (lf 1099005860212703244) (lf 872488965)) (node (lf 12953329809) (lf 927851479636181027) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 14630469708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621449416) (lf 945847187588923430) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 42333143965709) (lf 3293523) (lf 765702102780821540) (lf 42333143965709)) (node (lf 131403384971407) (lf 7379535378184181071888) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339945998) (lf 8265123229802647207990) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 108858027245638) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 3383707) (lf 7305793452179133595690) (lf 99516339658901)) (node (lf 1098979476296204436) (lf 9298059816646293913624) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843353) (lf 1117024657037197388) (lf 1843353) (lf 1843353)) (node (lf 8389615707) (lf 738665111853760520) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 127550597431356) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9298140883638609985564) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 115455096930316) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 90163980304396) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 882795696851320965) (lf 3277107) (lf 765693304540315668) (lf 882795696851320965)) (node (lf 125906229436549) (lf 123158389325900) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646791) (lf 123159932829786) (lf 1646791) (lf 1646791)) (node (lf 8389533805) (lf 122606955757610) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 3375457) (lf 1044925280483246116) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 9298122862643030704144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16175079569) (lf 8855337980866691924032) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028069) (lf 1099000918181838922) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893331) (lf 927848735286345744) (lf 882803389674061874) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 9298240000213807661152) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 7305739390291907379208) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87971467575444) (lf 16107462768) (lf 909835982554611782) (lf 87971467575444)) (node (lf 8389107741) (lf 100067638165556) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 81368088805396) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 93462515236876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 882786895388966932) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060747) (lf 1080959575597350958) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943823) (lf 122607895281720) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3342697) (lf 945846087875969060) (lf 9731956873)) (node (lf 33538661834773) (lf 95667712540696) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 1008916274136842312) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 1099005867393450088) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330320810210796666888) (lf 927848735823216664) (lf 882806688208945208) (lf 10330320810210796666888)) (node (lf 106115288719541) (lf 810733699934355484) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839366271999406604316) (lf 860280996443275272) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 140754468946164) (lf 882780301003620360) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 86441664369572614215221262) (lf 878301994975412276) (lf 127550597431388) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 123157516910646) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 1004393987374891044) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1044936275599491084) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 945866977925742604) (lf 1204357)) (node (lf 4362346521) (lf 963877535123947578) (lf 4362346521) (lf 4362346521)) (node (lf 13490495621) (lf 136352327729216) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 105014367191076) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3391821) (lf 81371108966420) (lf 1138699)) (node (lf 1351139264657915916) (lf 102264245534736) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 59929625468997) (lf 8265069185507607035956) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 122608700588100) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3424633) (lf 801734196187250730) (lf 14161240211)) (node (lf 134702591025331) (lf 7379517368183718068248) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650887) (lf 1008919572671742028) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 7305577260705321746440) (lf 16712130793) (lf 16712130793))) (node (node (lf 3959644179) (lf 1080971123422527516) (lf 108857825738812) (lf 3959644179)) (node (lf 102816351084699) (lf 963856087936237596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843361) (lf 105014366601228) (lf 1843361) (lf 1843361)) (node (lf 2056439) (lf 828743699054886924) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 738671706776043540) (lf 1409392645)) (node (lf 303139) (lf 981894683016511560) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 16912449612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 105014501408806) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3473751) (lf 801730897652367396) (lf 1171471)) (node (lf 16174669969) (lf 8265042144118633463824) (lf 16174669969) (lf 16174669969)) (node (lf 13893197967) (lf 900822185156345914) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 108858899685446) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147957909) (lf 3539327) (lf 891806191956049962) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 1116976278525280280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 8265105228598277226574) (lf 16711950489) (lf 16711950489)) (node (lf 8255135803) (lf 747672308961034248) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 13423370312) (lf 7748524331441874059332) (lf 51129505521685)) (node (lf 4094124061) (lf 9298275991627431346204) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 14966030348) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 945846087204503564) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 765693307761541140) (lf 2617319431)) (node (lf 1026919682161262724) (lf 138551552344140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646789) (lf 131956428636256) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 1099000916034355242) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3490145) (lf 7453367401470543560740) (lf 11745222791)) (node (lf 102816485367955) (lf 85772107743256) (lf 102816485367955) (lf 102816485367955)) (node (lf 131956429406352) (lf 1116998268757835840) (lf 131956429406352) (lf 131956429406352)) (node (lf 136905641205941) (lf 1044957723190165586) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159251) (lf 702645107102547992) (lf 9002920932959310135346) (lf 12282159251)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 105014367084580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558077) (lf 9002839845076273135624) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537353364) (lf 16643981379) (lf 1044943972449714246) (lf 10537353364)) (node (lf 516151) (lf 12080218164) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1004411578487455764) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 93465736462348) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 81370034962452) (lf 13745036271623)) (node (lf 837765199679471754) (lf 1135039060579942512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99739700883462732043010058) (lf 7379535397975390371892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 108864469516348) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3375473) (lf 90167201988644) (lf 1204243)) (node (lf 64324987412501) (lf 105563317338136) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 7896134315027861192776) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 738665108095467528) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345582600) (lf 1080971123154092056) (lf 891813888537444408) (lf 10330428900450345582600)) (node (lf 136902151184567) (lf 7379535384781250838556) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 1004410478170505224) (lf 794719) (lf 794719)) (node (lf 17181942004) (lf 891787500258377736) (lf 17181942004) (lf 17181942004))) (node (node (lf 1564833) (lf 107214463926324) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 105565599039546) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1004400584444756004) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 108856349261836) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1098989367538040844) (lf 1204359)) (node (lf 6510092321) (lf 105564055633984) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 117661166649416) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757368004680) (lf 1004396186532397094) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033385995) (lf 3440975) (lf 6272640672762163413028) (lf 5033385995)) (node (lf 61026049777679) (lf 113259361976336) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124496039062568972) (lf 9298140896832749518900) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395719213236274) (lf 107759388057668) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29139004497941) (lf 3539321) (lf 7305739408983605051434) (lf 29139004497941)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843415) (lf 1008923970718318668) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 9002677715489687502856) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361547) (lf 13087653934) (lf 111057922768956) (lf 10537361547)) (node (lf 855786745484361882) (lf 1116978477548535836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 122607894986764) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 909808493555515404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 7748371182666264117268) (lf 4630683653)) (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 131955220676686) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 860285396771553322) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3391835) (lf 9002812838871671652388) (lf 5301739535)) (node (lf 16107552912) (lf 927820693310636048) (lf 16107552912) (lf 16107552912)) (node (lf 16174932169) (lf 1135009369000869946) (lf 16174932169) (lf 16174932169)) (node (lf 13724918087124272316468) (lf 945866978798223434) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6641530511650192507012) (lf 878285499884830736) (lf 828760191998033970) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 8855364980474223640600) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278171) (lf 9298239990318203011150) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 7305676339897124077576) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 13826023502) (lf 909834883042984004) (lf 51131384569877)) (node (lf 35738221977629) (lf 109962840309806) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 7248535564) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1098968476816801804) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 7305712375291212873748) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1135020368882270286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1908937) (lf 138554572243056) (lf 1908937) (lf 1908937)) (node (lf 7584210991) (lf 122607492628530) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3195235) (lf 891802892347424804) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7379400274593406222360) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026216531) (lf 8855446067257749012544) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443547829) (lf 127558314950748) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429905047) (lf 878297595049787416) (lf 1098976173398786098) (lf 14429905047)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 122609640030271) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 74772965195784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 878300895061114926) (lf 945866979670638666) (lf 270351)) (node (lf 1564855) (lf 123157382692916) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 81370236551188) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 97862709297164) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338245) (lf 3260741) (lf 7305793440084505690132) (lf 40133315338245)) (node (lf 8633913991695749628042) (lf 7084234350616960499728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 8043645206227906461748) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 14966030396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3482023) (lf 1098968476817391652) (lf 5570207763)) (node (lf 31339638464533) (lf 117657945423896) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007189) (lf 8265105225299742343240) (lf 2007189) (lf 2007189)) (node (lf 9150697582724241866934) (lf 882780298318807048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 13087506460) (lf 1044936275599786040) (lf 12416393367)) (node (lf 136901614280857) (lf 864776895462899740) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843423) (lf 1004413776705437704) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 909801898767892488) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 1008913530995081268) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 119859250413626) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1004410480049553444) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 7248248844) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p31124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8492e52ed87be1bd40a98350a5d715dc3de858ea5d3302457c835f17d14b9e39e8770a5cb16b490552e384220eb40c981c6a5c306ac065820aa5bf084c46d81c7104321dc41052dd843e4b0296dc229031d4b6639f83a08b2715dc2c952d78bfe18aa96ac6690cce171a969c3df02a60d32968c8d3122f246448b52cfa59e2bdc1b08af2a59f0dac1b18be6a59b25741b589aea5974b2c96681bf03823bd2966cf1903763c12313c5ff0c4d4b2e7898efd037a3d7a964c48d0936407a946c5e925194b1e4268878a58b1e3c3cb876ca5870fe401f8125251e104a95cd2b9160d4b062bb87bd0b1e494c59152bf880a19142e352bd8b76008413643a387ba0e8a95dc1f103f6063a420c86910814ae660b835f17e54ade0fc8207031d4ad6956822103f6074a959c01b0042022a958c06504d94abe30386030f510b2e11e82caa55b08840c752ab8e7e0e8a926c7c124994aa63e283f4a54f23b43f7c8cd0fdd4a96021818301214a8e12085ff04d121261ed822b07e901fe03f8848874b0f741d252a187ba1cfc1d2529f8342075294ec645015209f294dc7ab0d6e1d9212cc23f0bce0c6c12c52998b9e187a80ec6730ce2171a802d005203a401c2469028a03b401480e848b20154a5e22285cf082540762489005a03a406424b9004a52b124c24791c6a52700ec20ac5d508292206466888084af17a4026825690172334405529187f212640de9219248a4a3e441880d90d22032946c04d24154a2e24b84991e1132a63048ca8a5130f6c3e7823307e94a1e3e28772a50b197c1ec80bd05414a0e492892711f10fae3d783d3043e0f141f552818cbe193c341527f8f620fa293ec5770f721642939c23f064649ca93dc84d100949e620185850b0610ea93bc2b10146036c242484d9242213293ac64f0ca234b2939c04904ad49c693885db0bae4732938d0db0ba64372937c11909dd0cde1eb8336a4db00d4208808324d71fac43d525187a64942934c035082109ae1208071055a09aa933c1a3033e120a932c86b24c724bc424526191a2497e493881a8e731cec39c85c6a4bb09041354ca9848232a292dc1e501d1496639e8772a4af06542a352558cbe1a12929c87311af236446b5251843e0fb2927c73703360e4a3a3c3dd0e8e493633387a8a49716041ee87490f5149260258418a48f1b443b841d98d5e046416e41d783ae07c40ec524585ee490e07e8126a4831744126523f8bee017c215523d810a20bc3f5c9230fd548ee43c8412a4731cfc3d452378f821db291ac8b3125e203a919c88510f110361fc840ca4630fe420a522f8b6a16bc13d521b8eb61b0241fd21b107d1f7e3ef890b0d8148b637e815f06a14896079808e911b223490dc92110f148662ec803f08293f1e07f81269213084c0f7858f104624bc467488987fe1a4c07f84ea90bb20c4404c8f51011215e0a386e902ea1c4441ec81711b2247241bc46501251f9e1eb81450dd60ce43888857125e244a3f1c73d0aa502562f182528127025400980928fb31c5c39087a88fab101432280a9090917262e687eb0fde1f643f1890911da1afc2d0861e821b1004912410b821a042c1054007800e00d4019802f0062172490c8035005e402a3bbc5850cea12ea3bac289215d1aee3ba878d0eed0db60a98371031d09763f3883c84ab20ec128c8cd1111001e41b80bd2432001a03fc92f11ed00b6490888c800f08fc03f807d006a00bc018802d000e00147cd922d0ba60db490f825d1fce3f1c383825504a216b4171921b0d2a3fd43ad86bb120e1f54426885d05963f4419882a504d148b601a802f006200b47cd900d24570c8c914c5e7241922163ea888490bb001c00282f110b9489e490883ea44b115c20c522382aa082a456c7df115948862f98428a43300b42f4920a91d31f644744f8f8bc2486242ec3910d2a0b32427c7df109d20de01a8033005e00c42e4c85d1f1d097600080070bea097c41b87d511ce00d40178031005a3e6c90f8fe70b924834171921b0646488412e45c98b92179c30f92218e0e403290fc23f063a094290ec5e324150db60178033006a00b41b6521b9f360c647ee4839924620e290cc40108b2106290bc68f0c510db61b6920aa42b08fc12852138802111c20c48938fc6224a908c7b30e19482e11f825490bb13f47d8436da4163ec42f08fba84bb001c000833306da217412e520f924220da42ec83712422172906c23f04b1482e2f185e920114826076920791aa1ff647f87fc82b305640ae802aa40b056c0ab802a82a305440a7802aa4071cf40d18552a40302f40754ca980e209b2591c3d307d52c6658c836706b22fca58ccc1706ba2f9a58acb1916460da41ae8b1496472c64654835b16452c661b3835906ca2c628ffc1f303f607528fec19f0346121a8b6d1fd22fa126c8b651fd892a123c8b85141880a10048a0919f0936462a8a0c495091e464a89fc1fd03a90b9e1738fff093246aa173c49b092e3fea172c2e505ce44fa85acfdb1f5e0bd480042e7a282434c173914c85cb42d417e82e505f242fa8fdc7950f1a06841d1514185d60c0485b513fa27e42d68a082f1060e42d28a0d0c705da450289fd0c1227e0bd48b551f986ca0d9c4bc440f87f2103a8fbd1f723f200bc0198f8ea3f347dc78680391de947de0188037007a3bda8fac21f07d1) (ReplayFast.packedGroup 6 0x11a42a3537387d24c5c0ba5371819212c29b7c56926554b06108856925814db63a48556a657084c05692ed265623540f287fd01d14dae2768556a6d310749b3c6ed029a14429b2c15306a14d8e591933901d14d869a089030d0520863b3882112554b3e0e492cf01d11b2e365876ca6bf066c2a3535d82a60d4a9adc7af0aca194c94a53598bfe49729abc18d01254d5699c8b22a6a7051c0ba53518f622c8a9a7c1a30aa94d363048438a69706542b1872f0a8d4cae109932aa69308849a3c13103a14cfe3d6933f25d94c5639889330cbe09cc47b926310be4c541505345835a1a1e3a485548d031a1c3be8680a687084c2c7534184224cf299fc8d111aa23cc47a933aa67b1eec591533b8ece1e0c34153398ffe21ca99bc21f266b1ef4591933390e64cc646b859285372c8c14d884510e14cbe3de8b22a65b0114906532ba5da49840e45329817e12ba993c7fd01d54c960c981c8a6470724930858ea6431944341531f8cba1074258531d892a0722481c87512054c6e92f8810a6334c442c95317902e21ca98ac1e50729018e031808ea627163c988c8d712014c3e0798092a5c3198c15152cf8ffa2072966c8ad10fd4ae633c82c2a52f22d428752958b1e4a4e3b3929191e62342940c881104949fe46e88cea4ef1f944675209843a02c4904858e80c70184031820aa4db1f844124847908e24aa92dd25b039149a690492eca4af07bc470480181d21a0c4008902a49b176497e49058e5e2412922c0bf01d549060229214a4771ebc2b4858ea443219c46d520184e20e528fac5d9247524262bb8908926f0fe49364935880a49da499c7ad25011f9e1b187e692631604970492f892a4a52496c49b2525249e01a9296924b1cec9264923a59a2762490d2cf257124661e9927e882b0fe420a491187f249a2485c03f252124162bc925691ff0fec91048fd846e490246cc03f248923363df924687db0f4c1f642a187b20a8213ac23b04e911f61fe847c9147086c900442587f61092215c3fb08550ce61eb833884c308e4130425f8472097a151c3d9054511e61fe847886770f5c19d433587ae0cd2126c23704990b3e11e82ce859b08f4166487787a647d21f4c3d307d10f9e1e983e687cb0f4c1f2441187f21042274c3ff09d1109e1fd842688530fec214442d87f610b2272c3ff09c9139e1ff84e68a8f15e42a344af8afa12ba40dc8771035042643b810890eb21dc43a486790ee219a423c877108d206643b8818900321dc40041ef91b207ba40fc8d9103d226646c889890d3236445147ff91b21ffa40bc8d9102d00464348010906b21a441a47f590d21fd23f8c8690fe11f8646687e0915f233445748f591fe23f2450c8ff1141211647f88448d3f246434f48559232215245ac919116923ce4938924917f249c45f4897924e225a430c92710c1214e49388529087249c42148dd925e23723f2c92f0fc922f649788bc916724bc459489b925e226a42fc92f10bd239647a890a919323d446448c79222231a447c911111d199649186649053248441447d392421f4a453c921114d1e2e49b878a91c724c43c548e1926a1e2a46fc9330f152376496878a8d3f241434f466591e619922d5c8e10b5520ae46f85aa905323742d5482791ca16aa412c8e30b5507be41481ee9047209c0f7481b905607ba401c82503dd1f9641181ee8213200c08440118fca00423f0c7e100211f763ee80108fb71f6c00847d78fae00423e9c7d30021164610985770b222344493881b0326071c49287310eca233c497885f05ee0e4e1ea8392872b0f541ca45458af21512285c57b0a15143e2bd850e8a2715ec289450d8af61432288c57b0a2112b62be84ac896315f4258447787fa11da23dc3fd08f511d61fe847489d70ffc275458f8aee163a2c5c5770b1516362bb858ca5ef090c97b443b8b0210ea975c21f25d54b661ee92d88fc716043f152a987b64aa2958c24125614afe12192bea5570f74955484986f62122976c21d24f949463de9250a4cf1014933526f8d5e49ba90cc3f92431493e1ea924e812b08fc04a523f87f648fa924c4012491487e024921e85630f841584253847e094a25dc585097509de121827684f7090c13d4279848609e220cc4010831153e2c0854e891310142444483880a120a240c40509010d3e1ef834e86a70f7c1a9435587be0d521d3c3dd074d0e861ee83a0873f0f741cf426d848209b2134c24104d109be120826e84fb090c13e42dd848a0b72277c40709dd099e12082668873100c21c451d8b0614721a6c3df06990d461ef835085c3091417042db848a0b6a16fc24505bd09fe121827e886f100c21b4433880610ca21ac403086912162028484890f101424343f587b60fd22abc5810aad154e2c085528aa316042a845558b0215528fec40523f9035e20180d6a57b0de4976529d84864a722e2c5c5257949ce2f3927284af08fc12b41d9848a0762916c3df24594c3607e82cb24f6049a985c1712613234c409c919102509ae304826aa60f00fc2095305824e4a3c20953038b721b82980c85b1173236445c48599232216297fc1a1039d4bf635f841325f7220448652f981fa4b0a97bc2a7014209ea97ac80b12194bce30385ff0e4d10ee0d587e281af01c4304843a81a7035c069802a88270fe420952f1803616cc90552ef8b76)) (q (ReplayFast.packedGroup 6 0xf741f0801d04fe0a1471f42c187be0f84134426f84de384c77382911b7109be16083d104de51446ba426f84de51446c6426f84de0104a3d94510d2e35e4442843f10f2104424b8d848d2f51ec1ef83e104ce09a4a288051003a16dc6bc8d7d090a10fc323c4a511fd09be233879d07ba1e9c1ef83e10d2e16dc323826f003a09da34bc3dd07c20a1413c94511add0f4616094511ad50b06a3d82c11d12380475a8041088a0f44753848d0822220c41a88fd05da39da1e8d47b29160a1472442c187a20b046fe8d571c2e37c434b8e049be300d42f9844300b20fec11e848d0c6a104443c888310f6221441487f1290d1a5e01a8d570be6110c02c83fb047a0f44a458df10c6e390c47688250c3a187c34e869b0d2e1ecc33d88e1117238342088879110622143f8842b285e021a706c4971c19390e01a84431102104a160c5f308860164a3d87a7041200cc1608e9d1ce20a14419882f1c861fbc474948b010a187425d80df0cf2523e26b948d8a561352738c8fd05da39c2160c2c10886523448842c1806617cc221805907c20f6c441887b0fe223a404282c10c39523601985f3088601641fd892710f2220c43d88850fe223a447f8087010a187430f8215017e02c43d986510cba2002a45c3dd07c2522632280a904fd521e47488ff08561a7434d8697010e187430f865d285e1ecca42c8b911c104366cd810d07c20f7c2d68268a7cb4f9430f5483a72e1872a40c637105151f62db8484a6634cc442d410d9b3651f4086547f8afa03240f7546981fa0bcca34547d87be0f840098266a8f70f7c1f0860900e209ba951c3df07c24a8aa3cc03d05fe05b4a34547789661f52212c5f3084951d6033843888b7011c22d8418a8e706ec093547181e6023208cc1190d5e0b82a37c047083151b62f3920a9c6f09e413b8e258b5e00549054d9b9b3638941498e36a8d7049497a86bea6034c04a195469824a217447e5467888617cc02c842aa8cb00f4a31c12510ba0932a30c43f0be64a62a2fc69d020e13a2a2ec24d0d7e2394418545b802e48327c7c0471f1d516634a86be8583037c33c82c0a8af4c04288545595e20d7c5e954538a6a0e0a914c045245151461ef83e100ca099aa27c3c112314d8e10d9362a89b2db464783bb18ed1aa635686a88ecf1cc43b3544b8dd21c229d1c0c9274551269ef8760a88f02fc45b88b31142233c258877d2869511602b8035010e49ac2075443828e1ed4a20c219287f05c440988d30b2550f60d687490aa54fbe3d793eea877032c066802aa6734ce41f6543983261cc41c946fb8df60d52a1bc21d278d50d610e8592a8671bb40a68338a8630f3c139938ea85f051c374850ea85b0b14359832c90430eec410542b8e221e1c33f42d3a40a00ac1698350a85319743415427842606542ae9322a81b0d8ca06542586c605143758338a84749d46a786531a51508630b8c56a6bf244c0c983bb0e624d7aa0fc61718c15076327876aa837057c28e54198e5e4a52a0bc6e90e1950360a2940ca82b401449791bf0936478a089c1170226082aa09cc0318be4e3c5b24baf8aca159c2ac8bae95db2bb42b2856915c12bb659c856715d9504609d81cea81f118c316540d8f6a4c2610c930899871cc43978cc2a8170dec0c75409842e0f043d8836507d1501e1ee81a1041550160d083a4a77702049dd539986324e62997c21f04e60eac39b819b265e0e54a01c86110d94f8e9f18410a4cb49941505401843e4cba9afc85f072918be39b935e8c5b18b42d6862ea4b7083c3ff881f24b54ffe05f820f247748ec9e1d20701d104d63dc821d278504ae09581350055208e41180e8a6f308749bc80eaa4ef15dc0a392770b254ff602b8260a7f702040ba53f9823e08340e353f7842648ea9fac175102e216a9f9d3f3176215ac69553f38ad215945cf53f1914223529f7c58f25221d929f6c4ef0a054fae10a93c2a52b1ebc94a53e9880e10142a85385803e04fa98dd31b0385227e9c2889e914b206c452482183261cc441081c8a67f193c99f53e780ae17d493645918ad216429f2c8e91055065e0cb8392a7c7187c9f0c8e910f54e861ee93a0a7bf4a442c753dd90264f6e43783eca7b3181421c53d78a021aea9eac5e704a54f4e90a8253002a48ba9e8c8b511a54f3e9039390a79b22fc46853cb96464f260e4881f10e54f1e05f80e8a78b4df420953c38cba02fc40053c19166233c2c9538d83264e329dfc6831202235c2c553bd833a067c015538d87764e329ddc14502e94ee60d181d4a76f082c1a482b090471ff441153b5917e22729d9c1a125414ec614391aea75f113c25d539b911a104a942c65f017a233c46a92630ffa23d4942939b01d14eb63c787970ee513e697384f903a54eae3d883c5270d4ea63e1873f0ee54e9e29780928def1bdc3d453a588d24e8e33184aea7431d0c1d186a98d521ea29cfc66305414e76112929ea7370a2c3415399809248329cbc8e9105d4e561e78ffea72702f432f8800a6a30f1c9a85391817a03a29c7c193271b1cc41ca52238b06488a9c5c7b127132c8c3b388f310d94e1e10d80b126c54e1645a8510a70702040755319a6321a0a984c593261205d29c0c7b925264bb29b0c7bb26c14dfe40987faa6fb20d4441537b810203b49bcd2070b254dde93187f6a6eb080c0c745478e6e) (ReplayFast.packedGroup 6 0x13f474b4d8b8b0616142fa85f31ac738d406b8eb088a301442c1858501ae10d471a845100ae36224c8c4ff132237aa5d2c53d243526461498dd090cf219c6dd89911bca49cca6f49919ac653ac74d8dbb0076219c76f899109e63b5c07f8e15246221e401688a709d6362c2d38e511c2e2e9270ad4eb1d3617547754d8ba98a36ea6b1cdbb10ce13cc76b8edf0a7a536c7634ba78e12245c46f4ba5a9b23b1a5cbc05f0bee10a25cac69325ea3f1a433c867132336ec775849d1dbd219e4338e9b132253947598dbb0b0607e410085810b0a117427884fd1dbe3b5c6f281d1037a2e54763853d174a2e9c20e8b8a972b11742c08585090216bca37499190ce3a6c4c88ec71dbe36ec0fc820109fa37940e881bd0b06161422b8b95172e533c5c4841d1d6526466dd8d8b005e219c74d8eef1c2a07e4100858107fa026c76f845709e213f476b8de503a21a4c29e80ff037a26445c584eb00f6230e45687dc8fb71f6c447947a90cf219c01d8dba91834b44388486790ce3a0476f853d298e3b1a433ce811dde1764918887f11ca21e442688831c2a358c2c185750b023b5c203926f1cc2016c27a8de480b71a5440685d907f20bdc46c80fd0d821afc10681950d360b3416585630a8a0eec0a288c111862164433881b284a016c9c74e819dde1764918887f11ca220c4068879109a0fe470a8d630b0616047408ed7080e49bc730823d0d2a3b7c27a8de505ee236407e86bf041a06cc16594ef0ad21b02a77c57f0b0615d42c085851a8234f40a6942f018e538645a88029d033a0476f530b828e08643d7930b0b1d3a0677785d924621a4c43f88e529c23a0436054e18bb248c443c88a70d2613ac07f8e1509ca21fca7094ef1d031d7474054ef919223942ec856d28861ae2a73c7010a713856a638ec71dd618d4a758e9b091a3b7ca778ed70a7a000c70a8eef0d2613ac006800508f6223420a4e15a9ce53c470a4003891a18d445588ad111e21fc23d80030829539ea7392731bc953c6775828f1d01539ea758e9b1dbe53bc76b94c71d8e3bac246803f01fe539aa77cedf1dd6531c76394eb1d3612342c18581080e49bc73084f51bca00fc07e94e7a9ce1052a76c06724f153ae2788ed709f63bbca638ec71dd61e6c3c985811dbe1db4248853d0eb2349aa74c635092214f423a54e58b061614a7254e79106203409181bf1d011f7e3ef887ea9cb019c2268434a9c7123c91854e185fa3a02a6fce15051a3a02a6ec5bd09dd5186a308882a9b73baca6c828b1ca153662c085850152191424454d78d4a0b7aa6ac76d093a1d645d054bd806e03fc1ff94bd1259534e28485070952129c92b5213809a17a490940c78186031c3e954d18b061604a5c54cf8b0616042c28433086a16dc00e8488a99b49cc3b654cb893248c2a64c35507114bd697a86c0a98f16143ea8dbb1ca253161458eeaa73f03249cf54c38dba1db2a60d4b90a0552fe2bf858509a50966022825888ab1154a5954bda51e048a932c0c90cc64992a5dd3110d094fae21a8433002616b420c4d7591061fc49f58d7491d7239447554b9880e49baa5bc30b04994fae43d88e911061fc443c88850be6524c02c861d27d60212a5ac5830b0a35d4a228dab9b56035c6ce54b380ce10d2a58c7af0ed552be37481470f6e0dac1f6886f102622d448b8175295b14442218710a9571d240d683a4a7131ec439793888d371a6c39882cca69b01c49a654a9a5a21c3291cc7c1247149ee93d82cca94f4f8430e54a5871e09f2a51c05f04bd3d0e392862a9c2f026c2498e169e470a0c7a14f0d9e460bd417b8f0c9e473c3c1858f22a943169c275549f85223cd2a4ec5bd04f922be453880490a322bc428549b89d2002c21554998e7a153aa4bc27b0b6e4972a4ac645090d062e0c5817f041551ee04d863528f5524e2f9844300b210a2a48c3091c9206ec486880b1f8d522e19e826ca90f1cfc3b7547f8bea4ff241cc8390fad51ee24a8478a8c32034092545589361042a0dc6fd283551462d785ad096610dc9e5c01d0909368601c80331dfd365e6d08d96a78b1edc1f49397998e1c32972c9130e214a9e2ed8695049a0b2c426882ca54708449e5521b820e1a742754ee7a8fe2382663c875123d33166628cc70aba2dea75ac3df07b60e0a753c7b70e1a247c43a83ec9d3b1edc1f64e99892e105202dc239013a016c0084e898a7a13aa73bc25d110539c63e988049cc716c49064dbd82da11149614da19b7a0a3c6d04e498d26486a721c90f106a093271fc7070d7d385e29e847a9c270214953861c9b3717cc30e410d9b364a8c0864e0d8b7a09fa702d26b08253806180824c9be300d4209926b010904366cd8df1021937f643c84129beb00d4441887b0fe223a40438363253137c61ef83e104ce004c1ef83e125ca09a2137c01324150436086826f1be217442e78dfc9be33a642ee8e1284df04341378d9a9143228445b4db9821e0b826c6c147282e361641e81708f2b1e543d18d7d8db21c9a6bcd455179d355e0208d57049935d602c80869adf1c1c5f14d6b8b7a1b8230dd3970c35355e41788e928c11e7602082c08d2f0f741ef83e10f3a099a160d3c5049909be1ee83df07c209bc16086970f3b007c17085b904d11a5e1ef83e104cd0f4602c816d010d0b061ef83e11bea398c13382c10b6e))) (q (q (ReplayFast.packedGroup 6 0x108e2ac8d4a801b140400694d91b960a2c21145018846142c006850129b20a2c6f94501884614040064639a7c24a62280c4fd10ce172ca6c85010516393c72383f909ea3934496887f11ca18e434985408c7353649398e568b53392c06b8e1e8a831d6435c450190ce13fca6c828b1cae1c1c90f8e408847219c6f584230b9e17342808ea08847219c0068deb0a16386c27a8edb29b2394c2a084230b02161424086310b5e16a4750803b1bfa0ffc11d88290d3a4e6473245a9a9b23b8c729879b0f2615fc0fc82010b0249cc12b8ef30eda0c641d28e8303aa39941c8875d198914062808ef28847160c2c285f50be6108a2c4c023027d150621e94cf1d7210fc27e8ea08a170034a6c82910506394a271c10f027d1366222891088e317d402b825e88473ae406b8e38837311146fa414b8bea17cc071cdef01ae380a070c21f0f7a0fb492992ea80bb15fc2c18461031a14e2007c7d309c620a2006c8670b0607e410085750b0a26440068de11bb635540e88ded07fa026c24985cd001e374c01d94cb10f2220c43d920f005a1fc43fa88e90a86017423d85a90c7218ec0708dd701ae11546e48d6900ae111407187d32532021c13081490e061c1c3828e6102e103866f68de11ba6173401d94cb10f200b4249809b03f208040e8805d08f618ec31c85a90b4e11dc2a1888507fa160c2c0843f0952040c070842b19fa01642308d6881c3173401d94cb10f2108c07087d28207137428140e18296173401d94cb10fe23244728d550b0615d42c08ddd080e49bc6e6810303721ba407041b98a1e22ec45a881b11be06e42c4856e80bb150c2e6803b299621fc4728879110a0ff46aa85830aea160429e85411bba101c9378dcd047a1a5426c87030e0a20a431c847111c222e439a850b0a1e10fc02e84288e6b15fc2c185851a6e15745d145438b0616142fa85f31b92035c6eb44d98d2a038635c875d1ba1003e24985830b0216142788ddd0a7a115c0078dd71a3a345420e8cec801f160c2c293ea801b13f426c899110ce1e6c3c984f5001e0fe42e7803b093200340708ec11d9e1a4c9188879030220a43b68ecb0eb229520c0c5830b0a17d42f98e2d01ae3aa2070c4990076219c2e783f909ea160c2ba858501361d546af8edd0e6a111449380e110f2220c43d8885241e00b43f887f511d211ec23c80e30a82060475680d71c6217d402b947f04be511430f861d0dd6197c0a287050a8506062f98059094e06042154755893200ec70b888d24611cd627a8d830a13060c283c461261d003627a800d1d8218d476d41818c3e021c3818705290a50ba070c4450b9e014c070400d8b4e13644c8800f093200ec43385cf0aea48c443c8883110a229c3fa8d711aba3b3c0c08d7f088a141c275800d0016040408285090cc2038c39a80e181c237c239ac8a5095d038e24c803b0372038c05a45098b021614a49875519f1141e2228d5d093200ec2e7923110f623a443c920f110a167c2c185750b0a1cd429f850729263aa406b8e2d00ae51fc12f94450c3e37c430e86eb0cbe051438280e101c6495a283c735088a357424c803b0b9e48c443c88a7110a16a41fc85750a0e2cf427080c70a112cf62bf8583167a33fc3aac44f1d5114263308d5d0afe15d467785311a561c0c3828ea511c1141e3308735093200ec2e7923110fe23942d3855b0d721c0c38288dd11c2233c75281df0b2506064c88d711d9e357426c800f093200ec43385cf246221fc4728879114e22142d3857f0b0601d40c187550e6a1154754843f0302198459e85070a123a6c2ad8e8f0d713a9643484ae9d3715fc2ba8cef166a14c469587070e0a05cc730c8190f152cf62d3859f2935060622a8ea9172e38b423081830f2615fc2c187a10a72060439344558b06161422a4755830601d424c803b0b9e48c443f88c911ca220c3fa8879114e15fc2c0858509ca13ac00680f702961d5469e8b3d043205bc230880f102633e445988d3087e164c3bd85109ae3264431a8ef30b4e264426c800f093200ec43385cf246221e4453853d09d6139407b800b005a026c23b887b11d221fc46488e511061fd42cf8e9b1ae21ae43ae8d730b9e39826b8c5cf2462220c3f887071d4a058c0c28d71088a021a752c7070afe1604691944316653a6e04d87558afe160c03a804303063a3c35c86bf0eaa0b8c09f81b1016a15bc05f93789d1f1c0470a400f89ea219c7478ea51d2617343498ebd1d3614f41fe8e171122224c4568825001e13aa75ec5830b0a17d42f98eb39c52035c7454e9b8c6a3a82740c3fd174a041c46145438a86150492b418180860604737c065012137962c185851c7a035c75e4dbb821e0b7a26ccec51322219c7728dbb09fa3a5c24785cd246221ec4748d8b1bca1c0429884d91b123986222861e89b33a5c2bf85851cc219e407984d89cc3362c30c843f1d62019c9524de593223b144338ee51b7613f474b848f0b9a48c443d88e90afe160c73087071cde061429c84610afe160c4c88ec510ce3b946dd84fd1d2e123c2e6923110f623a473087071cde061429c8de5089e219c4c88ee50b9a362c7628e97091e48c443d88e91b123ac402c857f0b0a37c430e80df0cf2135a730c8671d2e37946c585cd0c3d394602492149c2b118429c4de58afe160c21e84450a72060c6c44dbb8076) (ReplayFast.packedGroup 6 0x3a2a286d3010a19115634e82cb09d250cc3769456866b16142c180d702d633e4a68833d0f4217141ff89271d1613ec6f2814b0d8213ac2b18eb081ef03fc07e80f70f421abc04442079c56100c0b58cf900661744126882f11d220c44728833110215fc2c1947928c62cf40b18207087a14e4380871f1bca052c35f420780aa15fc2c184130c3e38a438084490a7106061828ba282d7118407994be82cf520c12640f78b06160407b80ff09de1e820a5c5830b021a4c34a87a124de0222061c04524150176426823d10520b3431894a480ab18342f685f50be6015467c94ed19fa17d42f9805519f2017417185ed1c56059c0a5932d245216c46f2830305ee2cf4061808882cf0bcc17f8089040e2cf2061ce2b067a0b7400f948a80ab01742f985f50c1a01546f280c30d72052c1838ba2818717cc2fa80551bca059c02e82e30bda0c2c17b814b0112030c0099214818749e4a458e2a8113160c2c2816a80ab17cc2fa80c31d7a111401a8d2b0be216642d085a30b4a160c2ba858509fe150c27984131b161e8443c80ff114e13a4275853d0a7e0604a6c805502d2059428888bb1036014c3e9809d0b5101562fa85f309e61e846c585a109fe150c07f80c31d7a111401a8599082621e445384eb0a7e13a444187f1101a34ac2f8857502460224043820f00aa014ca70851082cf17cc2fa860d167a059c6f288a50be617d459e81671bca030c75e8445006a16642d0816d09e6104c6c587a110f2220c07f88a7101a1fc427581230ac206f4a5a416780ba183418083031989030e30687510bda0cd42f985f5018613ec6f240c380ba17cc1848e7880bb17cc2fa85ed0c1a059c02e8ebd066a38ac22a8cf901861d4627e850088ab063422e80471cdd030e01885f30bea017475e84f10f4217d42f9805d1d7a17b419a8e79018637942cc82c11b150cd62c18585089210ca160c1bf0eba2e52061c05d09f63af202eccff007e17cc2fa816706ae34ac2f885990b42168c2d285ed0b0615d42c282c11bca1c7c02e841310f2220c453880d066a035c93c845500a233e43a88e2129a20c5c3d080ff09d613a496181270fa606540a3851102d2325c06194e0866b33fc01f859902ce17cc2fa82c11bca1c7c02e841310f221341ab85f10b4217b47158335256233e43a88e5b0d4a0c5c16e801f04d91d4601f841310f2229c42680fd25860b2c0b2833910b613cc45c87a10a2213a219ac331067a396c07e82ca80bb17cc2fa8167088a017467c42c199fe00fc2f985f502ce17b42c185850582052c19a843d088a10cc67c8e2b031a0114737433599fe00fc160814b0be617d40b385f10bde16642d085ed0b06161497e8705066a38ac2278432866b00fc209887f11ca1b0497e83571a56160c2ba858501ae1d4446f88591a96396c19a8313067a2f3a6a5c03f082621e442680fd0596509496147518b0a160c06b87511cf134ae2c185851ab6035c6ac42c18b320b0267fc5f30bea166430686b90a02052c27f80411bca0b0616085990b421844a2e4cc58d72052a103c065291505ae72d80d71c41059e2fa85f3167a081ca68816719f205ac01887a101fe352a3d0c5830b0a38c406b8eac82d705ac2e4c60d114905ae2fa85f3167a1e4c3d0860d1bca1c9c3838be302d6140409b8cc482d717d42f98b3d1bca1c1c3c987a10c1a1c9c0b38cf90afe160c08d803102da4adc29c8d4b087a002c2e4808682cf17d42f98b3d0b3216843c9857f0b061e843068d2b0a8633fc6aa81671bca1c9c3838539087a117497e8ebc82cf355410394d10be611547568d2b0a8633fc07f85f5167a16642d084fb1d7a059c4168833114e202c44084eb024e48c42b08d8a82cf53442f984551d5a33fc07f8d5b0be216642d085a30b4a15d46ae843d08264b0c43c888302d6059c453880d09d613a40938511032a22ec40d80c7192e0c6c126814a992f15fc2c28c970aba362a6aeccff01fe17d42f9857f0b0614e436886d91b1635740938a55837a29526aec5990b42201440488a710fe13ac91885590abe328a6aac20729a217cc22a8ead1a56150c67f80ff0bea2cf42cc8163024a20244058831121a35546f2824d04b2052a6aac5990b4238fa67fccff007a052a695c183198933fe30686b9007e4a3475e42078bea17cc59e85ed040e1e841a88cff0a8634ac7158d5500624ac46bd4d558bea17cc59e8cff0a8634ac71582070f420d442f692b119fe150c2f985f5167a34ac72d80fd19f2352e0b685f30bea16642d08dbd024a3af440584fb121a38fc6f24d2b8bea16642f685830b0a035c21984551c4235b421e844901fa05b49618ebc99ff17d42f9860d023633f60068a5499f3160c2c28d7b01ae35b2662c4ff0c1a046c35c814b0bea17cc59e85990b421e4c2bf85830f42379439387070a7213f421e8ebd00824bf25d1ce790b06161406b8e26967b160c2c28e6b01ae388a52ac5830b0a36aa3f4d20f0fd1052e2c18585029526462c185852965229627f85008eab1fc44454735843a49a2381c23b0b96520235cc79b0f261404a6685010d72012491587031de63b943af8e868e071c0c3ac875d1d051c0e771875b1cfd1ae6280800d1b6e1e4c3d080492456487c39388670afe07e410085811b8a367c0ea87071aa2352c2ae8bb68c770d94285c171262e0fa2280c00d1b29)) (q (ReplayFast.packedGroup 6 0x245c71e4dc98062372271ec97102e20bdc3864e2d8c2e1bac7164e398f561adc3864e358dd6051492b4e318f6a08642c94e2d84322302128c83b04a248fa257c495095d38ae278941a9bdb1ecc6f64e0b842e382a714c41d0a21389e0b881e30385388e10f8e0a9c43042c09f4ddd9bba246a70fc443088a46ea70dd2eb24a621da705c7bd266621da701c73724fd37fe02b8df09bf7044c27748c19182164a6fcc6eb0e2137de18a81ce9beb00d40428df3a4d624426f7d2d10b2537b6375867f0e2237ae48b88fa9bcb23546eec8f50cfd376e44084d89baf375c86b84951f61375e24d848d1f69374e2478ffe9ba339c40934dcda39a479c24790309b9700d42228dc980ae11c43f480849b8b088c0e74dbd9866194c62f4db198320ee45fb4dab807e1a549264da5828e4c226d0c29d08e1367e62f83c51829367634a80fd05993666a5384109b2b39dc2384d8b98320f3c5ab4d838eba3e12103c0fd040d35fe00e827a9af7029413d4d7787f247d26b9c23d1d0135c62e78dbc9adb086493b4d69842a4dea2a0c5d30a8135961848e489abf174ca484d5d8ab650626adc03d28d1355e2e78d569ab31eb4a0e4d55842a4eea695c3b9262916461da8590926b0f8449a45c9822a17222d2c2130b4905ae01e816a9a4b00eca71414b8b9e052a67fc3dd247133f601d94ca99f308aca054cc581924e922a3c19b0a8d325e1e7936e97470f0c9a04b958082368259ec3bb287129561089350925b0fe4496492787f2249a43bc7bd10ed2706022921c92e7046c35c48498f8a21222efc581240513662e784d888cb177c38e846525ad25c63758336922713b446fc1a30aa522963cf87990d624b5242dc5bb0b661892418c06f08691fb60fd81f303a11e86035820a8ea317d412f46998d320bd4179908c8d33417c18591548c6318c48ae830b20c118c617a82f32135172610081ff0b8b1aa416f45a98b0a034410545a7842e05c22d2c55d0b1d168e4b889730b8d1686108821b042e29ea2a1c48b0a7a2e942b8853f918e22aa286c50d092e12348ce450da31e12448c545018c9e1eb4341447b8f221e643b64455844a0fd21e8c213038d0cd610981c885831ed4a0b42078d2a0b2a0c0c7b504324f04a17414b887e4c1a07bc0ff1d11022645384e8801b003427d8ea1001a022427d8dff051e39d2044c4fb0c1a1ae400684f301123a4c07f80e31aee110c01881b71cd205b41e887ed1012048c6d481bd1d2d016e9478126801b00340c08089087e173c306814b0d72179c01f80ff00b6104c441880d018635cc07b8d64829700340c085c9011210fc2e7803f01fe104c441880d106a05ac6fd8d9901ef0beca39405b806a022421f85cf1c0a0f42006c60d001a13fc280803f011210fc2e78413110620340c080ff00b603dc10382470296049c1608da5037a39fa160c28d051e3702103c0ff007e06dc6cc8dfb029651ca006c181011210fc2e7860d1b3e003401b80ff0826220c40682071bf2179c73381bb024e0b8c12942079b3e0a34733418189e636c40c082071cd90966a0b88b31225081e27981b71c160a3473d41b78bce0c7c12941818c1a003401b8089087e173c2098883106a1fc4406803707a2360c0b58e0b245209641718e7b1cba06ec921416b85fe093207bc31701ed052e0a58df7060a39620a5c2f305de37ea07bc79b04021a9419e82dd05b6007c07b405b8c1a016c0068d9c80b738d404481811c5210fc306814b0b9e104c43c88a7005a016c718816b1ab206dc71694d91c3e38e41458d9c836f15fc2ba85810b0a14f424584e71a4613ac68a8ced0b4e1a64299853108f62ccc692809f04321ed4a6941b38a7a528470b4181823607e410084fb1c6a36740e881bd1c6a38f43cd879329aa38e202dc05b09e238a202dc181087a02241fd860d0b9e052c209887f11ca220c4068879109a160c2c0840724de388411e84dd02d635642ba84f31c6a38f417b869500b50606044860d09e238a42e7814b087e13c471485830b02101c9378e2102d615fc2798e3d05ee1a5496192fd02c6539a0b5c5830b0203fc07e8e31297238820a5c03f00821ae46f740f784ce0a941d240e38bce030a06bc03107a1022604485cd1bca173c27d8206811305ac67c860d0302038c35c80310b06161404480f71bca13c43d081b301ae38d40a58ba283673ac473c814b86120b0207bc4fb01130604071820707f205ac67c89270b0a160c04480d710f623a4441880d0c1a1ae4018857f1c6a0cd422a8163089e14e2044c20707f205ac67c892710fe23944418879088a18340c080e30d7200c42868eb11bca2034426820707f203dc08d8d2b0b0615d42c08503080e1374937814b011208f417b805b91b24bf496186c1059606cc0db805b0ad253ba286ce2b040e0fe40b58cf9124e21ec4748883101a21e4306818101c61ae401880550bce13cc3d083351d6211540b68b3d063e483400a850d02c60e2419e80888a1b229c2c08585047a1a745d288291d5218c4244445581ee2954091433582d633e422280550e024a62071c5830b0a038a0c0c60d030233f2103c5830b0a3aca0c0c0f702d633e401985d10b0616140c0824d105a20cc418884d114e202c44088e528f2518c0938207167a059406b8335011211543d0853f0a1a4a9c2798de48a7f160c4e0892709e2) (q (ReplayFast.packedGroup 6 0x17748e454bb8c064972926c035249952d602c8936a9631a4c360433584260cd2a56cc091c46308aa54cef9050a3bdaa52c28322753c8e7848f231e65528e02b923d806648f412654a1807e4932a42c5d524e14e66a428b7d076e32c2802d0052731526e3cc87910ee552463dc94baa917233c931939ea7e34fc49d1548587860eac5bb548384223a0a915d22b0a71430e8c28291218551ce1b192b6a74b1ee4a3953198f72086498c5399a74a4e62a40cffd0522433aa3ccfff22560a0c86854738ca24c62a34c273273d518e30b868487a306542ae83d0a8bb1eec1f64ecf9d9e4c469888680a8af4ccc928501188824042a0ac7b926314aae36987269ce34b6473892aaa4431eec3415005a74a085c1088ae69c93085c1088aea9bdf4fdc910938c9aa31ed472447a78f6a37bc16047a58f4e1e9431f827f1aa20284105492fa00a5054497849d0932470291fc869247d50e66638e38a84f017c1304e93828e3a4ca0b541d8276075aa0cc64d0ecd23be40688eea817085c1068a8aa7c3087c2c9517391e61d82460c7b50dd223027abcf57088245ca98ac2d1262a0e8a741c6eb06c2392a218c05f1d0501ce21880729c4f083408f8e26876b0ed45bb46cb8f321e4436552538f321e7c9295235876632c28fcc569246937de0d08df70745354605291f88847108c6a853df8f6e0fa26a8d3f31aa1108e9f98d3327e6108a9e0c48f210d4eee35282dc99bf1ed43db8cde9c971edc72553b5999e34341b58b2aa74b087c109821915b947e631f827e9cd339a46414cad8c0210ca514d1e5091647224f9c147028a32b24b3c96723f22f8c1b5896092cf27cc514836912cd4e6658f820d1701142e0a3850aa71f1edc3dd8d0ca6f715ac2b18d22a6f31b6c23d53738baa37d29b7c63d0909474e8e9844123894d46009801501b93b06374841d1d821442998c4dd0a1d4cb631f827aa64b0294105531b85a24aac98ac1fb06a14c2600a827aa60315942c752d186d64b4297ec01d086d380e2bb8e030b4932462b2855b192124262ae819512114b96203943d14dd3af631f82789c7b22e44394d858dd2051c6c287109b9308648b688d3122e1ed40a28ebd1b92503243bc36304321ed471e83bd10de21da71ec1450dd638f296fc41d0b264fc49b846778b7216f433b52d1828e1ba410b87b7078e2464732886f116a245ca5652b7828a1bac8c152b186ca2f8a0adc351069e056c92e52a7874235ec1d14e71835209ea736c7af023e15a473848039cda200a952c36b28121adc9cb526b8f5649aa948c11b038937763d986b70c9a3774385526b842649aa93fc241048a0d3a935c3cd24d539c6106858f11a62344409925f1ce205c2935c5690d6e49ac2c751d7842a475a8cfc2d907451abe0af86af2835374e8cf8dd3232520f641e85a6a4f3053471447138e263c32285c2170a151abe35783548a17047c1df850a9b9337246fc50e186c237e23bdd0e108824362389c6e911664b92387c7130ef61c3a8e8c6e90e2146d67b991d1088a46d2937c7af24dd49de0d181d0a4df15942c5526b91a6234448b88f30e1a1e0494d4335866a1632934c0b3284d4986050827aa4af151c9da8cc4a4a7155c0fd851c8ddb03240a686eca487051c732523f88ce4e8a91cc3c506d6246291ad3df0ecd435648b88f3113d382e1b58e0a9d5b02cc756489f8d6e4352376c41d0dda227a914d2290a7148ae278851ca45313b4a0d5203832638d28fac5e90bce47320bbc0b30792047c2b38176a3af02047c551839b0a1c328b6c7b50b25457600f80dc8d33057c1aa4631841a1eac2b493df2961072e31886990886072a8aad2611ddd35661e486b71ab143963c8879f06fa1c9a6e4cdc9287d435e96f858ea0bf0ddc3934e618f6a3172318c6311cc2417c87e4335a4c20cd2726c05928ce1d563aa80848397072c72650d58ec61e043864ded8c2e37b285cc11f02e1417e17b830b2179227e44f84b0a077088c2d44f8b828e3c3491a81749c3715a41e38e1a9ef3046c2814f49828a4c22786c1471dbd3bce0a289708faf02143f587d69ddf084c1db93249dd70ef47114edf883a3b763748510922b23cc48a4edb84323af276bc7b90b253b3e3dc858a9cc318c482146998d323982763c20d263605c26f2c6171bc93b060f484b09d7b4cc4a124eb987922e0a759c44508864352756c11f02ed3aa602092309d4b1bac1b187109bcb1ee46f285928dbf1b7c2f54e9b8f7a4c22749c83d02e93a3e8b68ff11fce12347f54e8b8ebe1d6c8c14e899f123df424a8f069d0f13b429c4e838bee10b2740c48d082939ee0af83529cf301041264e779f12472422091d69ceb08742c9920701c922fe2fb94a283bb08441e3891883b722fc43641cd8e4a18b20e5c2471e1a3c7c1798f4882ef072c0ed81cc82e705dc0ee81729ce3078c0e34d598ad24fdc9488d589cdb21644b845918f5e1642206d29927c21032735cb2519960dac6794e6996420da46724e67a30a3d5422291709ccb085c9b94e61a1ca40ec17b90b89cbb2be408f8b589cb7193c66c4e598c9e194467a43a7835a0e9a6ebcdd721d6436c24590f69caf01c492e4e538c9e194461b4e4d9e1a3cd2725c3e9198e1c42724c6b72952164a723cf791f1610fc7b84e4180de146421c4e3f84321bac0a287b50b26234c71ec81310b2) (ReplayFast.packedGroup 6 0x1234771409f813e36246db95831d2e0c8c43385cf2afa384435c803f082221e46f08ec500aa0fe404d8429001a3b94abd8ee30c6a20a42308a2a8853560c74b957d1c220c8c35c803f1da60fe411c87d308a2017c758409fab063a5c19188670b9e55f470886b9007e104443c8ed307f2358c04f8ec529b2393c6db82cb847602643e9409f9ac6560c74b832310ce173cabe8e110d7200fc2088879241e3b4c02a83f91ac215d4165800d0472511412f87d31bea05940b480bd0136027c41142cb91062034ac18e972afa384419186b912e63b9416588d92afd0b2e77283232afa384435c8d632b0625cc16582f72afd0b2e772957b10fe239443c884d110a55f470883230d723b4c43380552b063a5c2e789731ac215fc2c1857525861afc3608163041a1c0438285390a06113ca688eb11cbe10a425384a90d360b2c90182cc864755f4708809506463b146f0d4d91c9e36dc1458ee28647560c74b958505c655f4708857f0b0636dc04d848f1cfe37841918ee50bb255ec692887f11ca1afc380845f2b0f04dc29c4e7f85c60fe476995871dca4864441880d024e06ec73f55879da60b8cabe8e110636397c73f823d0376049c40287d31ac627046c45585ab063a5c01d8db6ab0755f49468e10932310f421f89911d61358e2c1858500ae01646b15581887a160c2c284450882219c0d58eb0aaff397ca6885029c87176c72194b0aafb39fc1478ee29da703fc07e8ed2aaf71a543498ed39cbe534476950d58f620d9c48c886f21aa21b2abcc56904264fbaabbc1a3044e074aabac0bd10451b1e36a86c70b8d4c8e1099322835717f421941a78356069a495c92b0ec555ce0d68749074524ae4958875164555c61ab83f4834f069c015556f840614722abc1fd0aad4db60d6936c8e831d043a285c6aadb13b4691556b8bb233f2966c5d9259955a61528e569a2b13b468a5567807655544468410aacb13f46ef4d77884a22146bb55638616543aaaac57d0af25552ab0cdaf09ea364aaafc29d057d4b3620992cd2ab555764578fc6aab71a4c2bc857b09c914fe2bc857b0d26556429f84e4aab315e42bb9558aaaf15e42bd86932aae1052aacc7590ad9555e96684e488eb15f42bc863508e910962be857b0849555604d8476a7fb06f4273853f0add4f460de856e89cf15e42bd80ff09cd200e23b802d11891a7634e82ca837317d402b88790372483c9fe40fb9dae4f4428840f981f603e407e8802a92b0114032808ea2630f7c37a87a89e6302a4a4a407180e23cc2379c6f30e4d44be27e81d09d6744bc89884431e791dee0f480e48d571aac759877aaaa72a4c0408af09e63182421b46ab9e623ca421f8f2a8d4f425c843848b21211a8e35586a70f511a8635186a10f51554610783cf015a0722aa7c21b2a9b0f1459152e181924b82aa5c87311ae50d2aa4c61728c61e1c388554787da07a4437881327f555163e4837d08a94ce610d933901d523be47781269dbb051c76e53fb842a4fea98bd31728b9550e3dc94348edb1efc3b655418f6650d446988d5122e23d4384953f8f0e1a12a9ec5d911b21a5497a553b886632b48bcc6050f513d5e7ab9178aa73185c5f0553784820ac2a95c21b1645512e30b865f2a56512a03fc65f0d0601fc15154638f66518aa99c65d0f66185c34288fb120222d4a995535a67203a242ec9150ec509360a9818e824300f4126885d024154ce4348ec0aa63185c3884cc7998e0f9aa97d52f18f20f14647552f877a0f2c669552d8cba4cf29aad35501d954ae6f58684aa53019c04755278c821202a92c37b08a9548e3688726aa431b4435d551f8dba1aeaa8ec21f28af1ef4a2b551b8f6e087ca2b551982a60e32a8bd39f274621a44255265a4ca5002006c00d10cd54562ee80ff28c9544e25a87d4aa2330641dd8bf69acb174c6b24d5f806e357aa62c5dd2989502e10a940a99bf1ecc66f4ef386c63bca357c6fd0d5d4dc63319370aa1f00cc47e534f8e7a4d3a73dc6fd1cf5395e3048e569aeb110c6ba400f87fe003aa69c57d29a54ede1f093b6aa1b19d433582bca923524476b50a78522429aa85c7b50b1d51e685494788bf317e42f08628a157542c148828b2155542e7e882851f6142a67d590a8a94b43eca52902c9f570a4c144828f1f5542a68548faf050a3f3a854c291215105ee0bd820aaa131ef460b5507a19e3ff41419128a9770194a5d55058ada21f6463887caa07029c2a581aea13f3ea4143909ea9c35384140828d1fa154065ad83b717f5537ea6f8faea77f1ee49df46038c0609a2989c7b926261a0aa7fcc09184e0d845f454fd9812309c1b58af89207240ca2e54fb9812038461154f9851a3f5a91ec5d10886016491e54f795f6302c1af8beaa9eb30d4605836117d553ce7aa910722e2372c8c254a9a18a3fc41419122a1530a2c14990a89e4352a414582911e4153c61e18b64a9df304c1e18b62a9db30241e18b58a67b240c99e54eb9df611147f354e7843e084c5ab54e58426086456b447b8dba11eaa71cf01087e3c1a8ecc44508824762a57c217295d488630b87b30e25240e4819220a9c342ac1438fb09f830a341408fc0a9bf432424790caa9b708bc95454cba9960e2aa6ac5d921f9533e57d8c3506d6302aa66c32f29970cf419654c78ba247caa62c5d50b9e43eaa5fc5d10bae))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa42a78219130e06440fd81fd0f2e1ca43cc83d5097614744c6898f028e1ba43188981135e48e41b593968c63198c773411d804e16fc50d89af04f61dd4001c401080a101c50b87290e5e1cac2a78a6d132625d4318811d231e46748d1800309d5286e2028407043e0f1497593ef11a2236c394872f11e621d42a7907312e91d963b086b30eca548c50d476582361ebc2c595230f5e009c2df88d111b623cc43a9055043241cc4d78a2104f653640d094030eca4bc43ba5073878a48e48ab8a6ca0ab548c4ba872f0eca0ee41e289651442373e0d094d88ec31d8409d8dcf2a461ebc35980270b7e41dc2ad8a6d12ea086482a836b135e28844f494d903422864139827b209d415620184071b1a4adc530941b1419373ea9187af0d66009c2df83b9078a26bc510827b29b2068450c89650e5e156c10c90550b1e0a248b988d09437156c2b28a4a8ec313fc3b04a17aaf24fbc10c89588ec31ebc2c38403080a101c3b0907320e2373c83a90770ad226544ac93e90a9e08640c881fb03fa1e5c39487990a3a12ec4c794d313191d863d786b30b0e10042028a172b0a420c84783cf12b2264c10c872f0b1e23444798761091a262a50bc7af08061014203936d27d2153c0f881fb0f2e1e3428e8a1707760ebc4ac8999131e28840a382190dd20fd41ab9182942f1ebc50d8965130e285c374814704320f1c8c19571144157161e783b9130d393e1e38e4eab87100c20295c189a2136cadfc0d1097556f63d89338a8071cc43978a1894bb10749b849eb8cba197c52e944713d5468624791a0920b11a448251578e5e1ec43b25153a2ae3f8c2479152967b500c59e52a3815a4a8aaddc2b7011d56e610087a892470d5c969834f124539e62ee8e78869f1bd41a755b7805a21e469255b583420e7aad9c02100364892090c0ff024156c6008889508f956be3d78908ab5b270c20e89be9cbf0b441a7834d0f2e397aad5c65f0cba2794a238a449be737cc04354278bee509aad4ca112836299aad3c9dd133e24cc4e855a593ba268c4d389d906ba49aaad1c3d707b22782ad0c65f2749495e2ac9256aadf55bc25d559f843a03a244eccc508d2227444b84a0ab3b0874acdd3c30b1d566632f93beab1b475421f91c6ab0b2654ac6899a9faf0da44ec49afab0a0acc4d74ee59fae3b92acbc21d2625565615a84d6ab27100c2038145028e298e507941b14c556460f883f4ab1f08949545585ab0a2882ac6d58d14e54ffe05693feab1b1574537558b880a101ca4c55898cba5052ac2d447056a523a4cac9950ac615a45344995932a156c4c95583815e0722510ca212b031004202892eaaff23543fe9436aafb04ec281476787761d9aabdc7fd11aa550aa23c6752af54da620e944726d155ee201840501b612eaa9fc403080a19ac25d4775aa6e1dd487b553785020a3c89c553184e64bcaa91c1a327d14dde8e28f6b2373110c8dc52f3a86e4ddc9cf477781b61dda927c221025e074a2d2c6f5069e4bcc0ad41c78326084c3da85a511a6233c468891710be497c92781c705d20bdca0b54d9844a074aa6ac64d26255316a628c30a9a30884a035277844249da85fd07b21a20c2c8d95033a0660c1c7725033a17e411c1789032a17f0bbc18490bea98b2d6c70d8c36a97f181437e9474a647064c2b383b701664c8a86bc2130aba435a94ac56904264a52a5dc7bf2a45521e2a4850297cf0d941ad8be6a1b70da45e94d6b8b5e35aa367d4bf298a436c2e590d88d8b1b1436785c6a8fb31741b48be0a8d71f14a4350bd84f609dc32183a2a087410c17790bc859b1a5416654458b9e17d46cc479d8bba1e7202dc03f0932016c20854198ca2159c989516d843a45b234cc6fd0d3118e6222863909b14f76115824ca29f12cc41850ab893642ac24e914ea6ab12cc03846458152191413d5325814612dc24152c38d1e18b2901d451096610648cfc013002a44b6a3e8436a157115c228849d052242ea832c88529253f5e17a83070616416a772cee505e60c148a64ee5a0fa0bb48324ee384360f0c05693549da71ba4a984ded86c637b20e4c1930776072237bc5830ded3b1635482e09d6302cc9514e978d2603fca3541df969a15ac57540ed85564972073c0e703be03b273fc7b310de21c448b88f52a7e1c4240dc3d7028a206a72fc1fb0745393e3d881950ac64a8a708c743233d37c639f92869bc31eb4a0c4db78b9e11146f84d7f84d2099c2db8d7e9b130f2c99f4d63a6224bb26b0d1b3051644b259bc27701424c92587c7b9250a550a4b6cbd706d230d24b5c96d12d600aa515ca2b25622cda515c36706d62c3a4c8c21727b91a764fa8be313f23c344fd4107820e1a724b9d02d0e0e40c2433c79f29760d4a41ecfbd05023f5a41cc2931f59208e1e283ab197d1c162ea85cf0bb247ca381c5cf29a91afe32886531aa51ae60978dc48d37090ca9b45758dea0d42254c7b7028e20f48e844a7a15644cc86d82832015114602685e9083110a641c825e813f054c1ef87a9013e4d72191c15307be1bf473d87a9013f0d541b880978736172202ac6630dd90036ac18e970646219c006958113223622006d5831d2e55f470883230d7200fc43380550b9e0fe4209809f10f2025c0068ee52af6114476294d91c9e1c0c7714097ab063a5c2c085850852025c2418ec508a3) (ReplayFast.packedGroup 6 0x213c167458b9fae268a270c5b30036000c9068421004e16fc1f189af04f651e2210c3c514420f2c1dc83cf13e24e744c1411d800604741e580270b7e0f144d7827b1442170c01483b9079e27c44c181a1280a0e7c3c682dd06ea115208ec6a70b16047451089af0006170c2d986e10a5e14cc30784e1080a101c97789d926ba1e5c4d189cd0a9e1adc210460f8c5616cc00d920d0b8600a4201835706ea061416e89d91346072c51c926b1311162e08e8a210006170c2d986e10036483401481310a6618ac353860f06ea0b744d185b300364834201858a8c1f28842e1802908064f7416e860e8d4f14ccad9462b8b6616ec315460f9346162e0e589b689c325fcad289cc8843271c4bf872f2af1047600185c30b661b84297801b241a00a42028407023a4db4a9182df08420b942008407030a140a210c9ff2582260a08ec5c30b66000c3708401080e0474ac281310a05047696e8a7113fe29a408e83670d6e455c48a8e388007000c297842089bf1ebcaa5954e87d71ebc99983ea895709cc6f7442188422772236c66325bd10864e680030a4a04dc3d784210442548c4e189d9138e1ba4397855b0a6611b44db89c30dd2088426f84ab119e162a255c9b713861ba42bb80210036226c45984ab134e054c1b884e1137e56b476093710cba267cadd89d089c3511c26388672b8512ae4598403080a0f5c25544df8aee100c202836d134e162c1eb88d3119e22d4255c8dd24f2195cadf89be88db26dc3d785770042006c2018405011e25141b69435134e233c46d83d726d2237443a89bf0cae553c25d8a21040633e2210c97f079e10040018137080e273428185690426101420386b327de1ca4397854f138d030615c8a208007000c06089cc88171f3422a411d8806101c37486eb14c50306060811d08161c24265885b0a3e10844cc8989132e185c4cb8401080a262c3268a2923dd1086265885b046213841fb84010806101420395230276140c25592ff0d66500c3b08421148224e451a8a37145a157c32686a723de47548e391eb23c6183c309814b09be11b4940442188421f5c32684010eca47248e386170abe29b23b2c4030ece1d923ebca53148e56ac30b86e9174d1d9e202855f091629b430b91e48ecb47bc21f91d48ec3548c2008403147e29ac528855f0ca656348f747098a56030408e840b0042100400d840510b60234384941d12b226244a089970c2e02047c18f6d1efa122c4c54709818250744cc44e18f5a1eac53a40e58fee0392255c3d307aa0f644d78a211b9e278a210c57b0af2298220fc401080610148da440b8806101426184c90816133c4a0894b129e548c28f8953129a107c4a8440b8992130c2e18029004216cc01385bf0b76006c2018405081625644b4896f0a3e548c2d1897512d6107e20e84690abe473a205c0df098600841fb84010036100c2028407011a147c255898d14b224ec5199523027602045228a5b0abe3dec7c08f751e323dac237846d09c2137c20f8421007e102c93644ab85c61004202840709562624a91813b146e140c51684690abe46fc8478f7b02da45ec3ce831f21d112ae2008403080a0204255841d03923d9c7b98f750916294a255c51f080a263ca918a61148e11a42af8f7a8393020405f8215028e3b7c99388b6823b030401084010036100c202840712f629e44cd9523027629bc28186b30a56147c5218a67023a29dc26184cf14be25540468a57083a02042348f72823b1ba43d986170e12247448d88b911ea3c3452f944724aa27b2060c0c12b02295a060c0032b02293cac0851f0a5600a401080270b7e006c529896b145a291c96883cf135e09ec97894788007100420284070006030408e81c926da140c08d83d1138d072625580c1023a15a43d782130b1e234492f89ab077645040e444ab8956030408e85690f5e084c2c788cf10be000c20284070ec21d944d789e514964db4a188a148ecb386c1b58a528ec310042038f7907a315a43d782130b1e234492f83cf07a112ae060811d000600a40108027003625e44b585690f5e084c2c788d124be10042028407095624fcac180af12ca4db44ba81952522140a255c213095625bca2384c1098e257c4b489770cbe19346f244ab8ad21ebc109858f11a223cc92f88cf117a226c2028407120a25d49b68965077607243b38de1092a25dc9d182b712bd0b3605880e8823b000c4bf8401080e55f2062c6eb1de60b3438640c192f61d9453c87b5043224f400185870aee0fdc2008403080e140c08d813b133638c446988d1102622d492f87610956071408e817102de0dac1b1802f135e28444f6941b07b2299c29c8909285e10f406080bd018a13843eb47658806101c0a381452b5104763b08403080a101c53792e527d2153c50e81fb03fa1e5c394879907aa4b8c28e84bb135e299c52f811d13d912ae4cd87611c62234c45a88cf0f6a161c2bb8403080a101c2ae958525ca4fa42a78a1d03f607f43cb87290f320f5428e84bb14ce297c3748edd1ada12ac46e4761832206549f48a6e800727743b0876500051dd6201840713c2506c4f346318806101c4e1941b134d04760a386e90c61000e35980270b7e1dd450d811d135e288418f831b04f6000cae28995873e0e840f8878d07e91dd63d785870aee100c20284070ad226544ac899926da)) (q (ReplayFast.packedGroup 6 0x107404080270b7e100c13e92f11e7e3cac1428f76880b14b400143d5888a44d21c7c52d147109261ea835f134e0f541b289a302c60f5410b84df00060d5c168834f0dea4c6c201840728360f8c202936d071e09244e3894513ba1434397841f139a156c9788327078a1acc9f7441fa88e16cc2dd801b09960adc73789b70c5256b420f84691375137e00186f507aa0d941ab89a32636277426f852d13991436a2389be891714c400143d586ae000c4d78a210f920fd4117848b07aa251405e899e8917000c3e483f503e64bbc27043d586ae26bc51083d500061f2422a8407080a4db4944897f2b46122c0a289cd080e10149b689dd2b5e271a245c48b141d138637a83528917000c5088a0d2b5e148c0a38a0a87ef269c1ad89a287ab000c51087c9135e009c2df873f07ea07c413d83a4849700d46f94249a5de26ac168892284131cb4395882a83c706542b083c31d6107266e692c92386125480641c78a1a374a0ccc21728b904fe7e0909e823b08748b680b1279d03e69e1858c818b3dac7ba843f1f05000e4ec811d000614944e14003838e273408e80032b161d342018407027e506c0e4895d1c62233c44d88bd0a420f5406280df098e09241258e3111a6245c42c87b50802100c20383630dd638fc7528ef30e1a185422184450d2a1b048db8907114e517a062ce3111a6245c42c88db04321f04201840728361ed42bb874d091605141b18edb1c7e510411c80570062134c7798ea506c6100c203941b0b060fdca23953f0cd6078cad180b704121ea4371881b0e1a03e434a85cd0d82241c42687d303320312245ca05010225221eac003023a071c4e68403080e04fca0d81c912ba14841ea87b5281a122c4a484d32a7e281c05b80b11ce9122eac5940d141a10142638a09140e15642348f7a87ab38c446788bd1136562c010801b00ea0234a0684c7049728345048a070ab233142a38775140626bc2108e0b07862612124c9691c62233c44d88d3122e1ed44b48a05146605141b18ea5281a51040188dc91c9a4dc20f1c403080a101c3cb87992add07260e48403080e04fca0d81c7139a1ed44d3895d136e27441b18e2c8393148409fc11d027d071e08e851f027f5604523411d827e14bc4e687b5023a50d446d887511aa1ff409f80032b1609240e4830f038d072610e80ad272207244d783c3280107264f289df049627a20e3c003027e09243da811d286a23543fe821d1306262c0e380b1135e4e444c0411d928a047409f852f1399047609f8003049204744d181c78f6a4f8446d8875043e0d9c1f6411d8f6a04fc11486e90006562c4d78a2107aa072418781c713fa260c4f889df023a380a0e3c1c90f6a1ba42bd81c71326261c4c0819b0e6e0ec4139839510c2238c32b866303c626320e3c7b50916071c9918a4a838f0ecc2ae81c6891728641258a1487ab170c01485bf1ce24aa41ba82dc861f04c40eb42498802101c36e81370a05078e20184052b7d04fe09f81e30492258209fc13f0493547c00141c987aa0f644f1413f83c60c3c00d8029027e260c0e489ff0b1613820e4c00308021014203958b13fa140c29586b313ea07244a384cf1402216c4fb84c50c2e15844fc846923c107260e489f9288e130c4ef824914010c3e0f180030916258418781470006122c28284e113fe14ac4fa854327f6251c26784c5140248844fc454393ea203c40a8817116623d448e869d098628043d9954889c3051c20084070f6a08643d3943f0d663de2245c401080e1b74abe430f86ae563c4b341e383c6008400d8029004e56044b5424b879249a20f1c14706d21ba40f18a210f6e085c125830f27b510863e0873f0ee20c4627f81d6861f0da4409891702e20c24386424b842e1edc1b48401080e0fa431d886f0236245c270870c83c70b8c00185c30052078c112830f03a61fb40d082df2b1e0f8c4d793ad04950c3e001830d89fe1aea125d2ef299109263d9944a83c7000c0f18249041a1082124c6e906d2051c171801b005204fc2d183e3135e009c2df827b0b6648343a68401080e05c44078811102e22cc429891d285e3b7428186b31b1a1c3c3d9860f08021014187824b04920c348289053091610fc209853d2a090c3e2008405061e0c4481e90390792150a186c0210802006c125824905020c34315843d088610fca388f148c5710042028d9b11ce23b44538881174a104c840460f8be616cc00d82e3241a10048419041087e173c02094a7082516ae1e48eac8b47100420387b50432460c270c6b30a0510862008405125e262a167cf211e45078e08f897e8007000c4ee4143843a2c3a08ec65f0cc6280426389f88007170c2d980030dc204742708a2112ce050c5f18961042e48e443788731026235c16789ff0802101c281851f0236078c4fd42cfa5d6156c70d89fd2a46260a0a1c003023a13845108967084216cc00d920d0b861b840a18979281221bc439881311ae168c4cc82cf2a4629c4536855b25d5168e01484010036101c0d8813f0a050b3e20084070a06147c08d8a6503c7051c2d341438f62050c0f18cc71c71078e2e185b30b7e16ec20184070dd21bac2d1941b12c5050e35b87b107ee10042039409042e4a94437886b21aa1e0437286e70dd6204c42a885f0c925214281811b0b4e0c4418681e3028608dc14285ab072a) (ReplayFast.packedGroup 6 0x95445f47d787964a6a362c3672872513a001c0030d891b1e00186c68e83000c3a041a78006069a3bcc00327791dd600188a48ed7000ca1d42d380060b4a095c00302551da6001901c8ecf000c96a473980061ce23b2c00324090546001815082b3000c0ac402b800600aa2e3c0030b8d1d862ea89368e5f149437f472d83fe56e232bc2130cad1cae3d98ed28e37123cab347158ba23802285c7b70a151c3e3de93e08e071774381470986ea4f72376c5d102d51b9e223920281a7000c14e821f01a51b961eb8e348cc71eac44f46578f5e47e2285c36b0a1518c61e68e6c8c57110c72645c18f6e43822d1c3691c7d00961218025047e51e20cdd0ab1fb9009610f802504e608fc12190a90c55009601282450486168c96c823f142619443158281050e3ef2012c9cf033618c412282430b464b6401285c1099e131c15c8485269e26a410f83ab143e289c51192571449187e0eb81d523fa4f5c497419b8336187a234c4692a2d066e4a185a30c62563c1ab86630f8208949dc8657043e0f6405e89c504e60ec42bc819b13425494245895b134a08540a281ef0fca212c407939f1aaa26f425f89b28dc302c4328880082e71ee40b946a79c621a761b1817111a51a6e3e192588cc7557c10f46318c62087c13986568c6318c432bc2450486168c96c89a88c6325f41db8243137202cc7e7462b847e090ca7c90b28b47168c11f824328f1187e10f829d057516d60d193488b6708949dc45a393b6091412183cf077226a4ada897c843f168c4e4899d0b66033c34d865705660adc4e789ad0b6a087c4d483ab267a19444dc45b3933a18c42d9862b0b6a187c4d483b1134116ce4a1821d0b664cd44d646318b6618c4315c99d0b6a18ac4d646318b66091412089ad13aa388c705835706c2256c96989a48c3f091411f837d0c3d18ae1d589a88b6726742d985a32b29187e36c83268c2b02fc99c460f9faa0a147dd45bb843651722dac24504860e7c1d081fd0f321a6a2d1c99d0b6626e42dd85c1004a12142da80190992168a2e1c203056116ee2dd85b3291916fe05f93aa8b7717042d98025090a16d400c84cb0b4516ce06d86750d35168e20c892e8a8f46b486682f5228d150e2b392dc8a6f1f341fa45298f6e4ce2258c76b0ef21da2245c36f08a9107e3cb878f2b220e8a203c41d113622cc25887871c51100e3da8df882e31bac0a2881310b2245c0b88ef30e1a046ca164401854a0af21c7c7150e361ea2124cd0b171a158c681415ba97e4d72048c5f50ba2187a014c047011d009e15c838a804316841f2401b80363d6422191908037110421f8f608007000c298840702b6000c1c78a2100360df44d1401b8492101c10c80271dae235447a838f135e288400d841f0cf2168a00dc24902c64bc40ad80270cf200a40018701004216cc20085bb0036100c294848b0c5202447a68f4f1e4a355c7a945298a5228841248407004e1ee40ad802900060df41bb8f4913dd14a61c78406880b085c98b85a687ef1764209415b82b6257420283f7135e101c10c899f004e197c9d289ba880f10144e643f7804e00a40018401080e1eec77583bd042e27acac9863b267a046c3278a730da2140a0b9c21d272503063dc9440804f05cc0108027003627444d380c1128a122c04789b7000614a44ae83f7139a0e3c51083810a6d14a6014814527f6085440a87fd01d6491405b953f137d030615b899f099a133c4db852912ba051401489cd1d360302294c4c7137e198c00185290dda270a0b9c0030a6a05ca1c7c0292a3905ce001853102e626dc001802713a2131c15b89bf134e267c02a8523138505ce20f895c804f000c013837306ee056c20184072836122c38f87250492274400d80210122268c510802902e6133c77589cc82e7288410b85b300364834014840108060e3c4378813083e05d40b98147146a1aac1858e46883f150c4db438f9442085c2d9801b241a00a492883e5071e107c2a1c08112890e3e1c78002883f100420186ab060e391a013c9d102b6009c001854309c24bbca238403080e506c20f4537805210042018f4d0a6e3d3a2a1c403080e506c101953f083f122c20f4537887e1a3c7a9441fa56600a4201895d128a26dcad68536804f000c29880030dea1f1c20184072836056c20f801b004202449788403098e00a400180270b7e100438e82b704f626dcad686ab223e0a0c7f4453781023d3a26fc1f307e911b63e3841f8d1e1c9a1fbc53700050fae10f83ea849325740adc535000500a6001853512ba101412483570006170c01485bb083e0b7c1fb86f508da26bc0ad446d8492107c10b836513fe151c4f8441f88da19e42a189cd04323b5c46a88f5083e0d5c26f89af1442168ea6d95a68a8711b433c848b083e09241ab80030b6616ec37a85a31442085c4e68629135614342a189dc88db107c1ab85a308da27322d1c3e30b4511b610c860f0662122c20f8a210f7a274431889b7098e26fc23682b7133d183e30784df1441183e20f82b913a1168e0018a210b171f242c1c22f07e9151e1d59334883f122c20f4543875e4cd2286c7bf2555137e1af89a6883f009c12485bf083e09fc010801b02c602342008403057e26ac4a289b7133e02041398f3f1e7a10fc3478f40883f008400d8163011a0924a2389af06be26fc3188945136e))) (q (q (ReplayFast.packedGroup 6 0x11148084a418f7e262a4fdd21504a6004c4fd4a39947229f251fcb5b1bde2fea51cc35f152928de1af8bf4946b26041364a33a00640242218efe945b0d143d446f98e86171a37bc6f70df2171a3f4c56916dd08d62cb8539099a08d2043c7e9010d28a63518502942b16dc50a4a279fe23fac2488fec944b426484384451e39288e798892e94434f048484a1f9f363e942468f9e943b180421b4a1b9436421478d84412115286e50d8445087e3c5a50dcf15088641fa50cc27d0b7a0b8250bc6410f5128562de86fe9427008c0b0463195aa2b4c3188a9094231c6439187a8941f11147e84a0da0163c24222902c93cb3ff44f28ff4825307d41018129031d146e7a591610882458a037c06f0a35282e05080dc941339ec29c4a078442073a502c03b13b9280e97a812693d339dc70f8f6f087e3dda1eaceb313d20f5479f49e9887e11047a040d781ae45a200dc01b13d24622500d4eb1fdd1b4e30587388a1b1b4c3cb850c840f3e647fa90011fb6081c96383f693ff05b47b149fd8dea1c9a4fdc5ad04d927e66ba8926939f273c7fe40d781ae46ba369c6d30ed906960d2820a93ef148c9a649f583fa07d40e949f18f2e1e3439349e193e227845be49f1878a0f0c5c949ef8a424fb24f6d4cb071927ae6c583c3078a2da24f4d199088a3d6a4f3d16b0616419a4f2c4451df9278e2f989dc93c30f3c66949df8a3210d24eec5cf1b31276e185900093b3015c2fa8e1293ab05f40c4820a93a30c0c86949cf8e0e40024e6c9cd1f7a172c7dd49cd8ba2175c81649c784464bfa4e2c0a70415069e0d38552935726ac5a84089811220124e1c5db007a52da4dfc6a905b912262a68488937326e44df9013050644da4dfc28505223f4a244c641091126f609b832893771d042aa427f873a09fa014c0f3005126ae5dc8bd917ca26ac5ef49b99f66438c14590ac936f42bc7dc828b21ed26ce9cc9478935f15a42ad8b8a935b31e46448c6318ee4cbc645451b8a364f624d5d3f127ed26a61d59336934f07d49ba413387be054c1054129825204cc06949638452033c10548539dca214c81b4807835a4a722abc47f0e8a155c25d44df85a2137a3f5c5dd1d510bae152864482970bac4b1406d80da01a410540d7a0f6466c7b188070fe2220c06b814b2325035e40387eb105e1bb406b90d0900f016422189a681af035c7b1845b8bd2116a092c037037a3f1a06bc0d7024a0c0c27d91b281af01342f488070fd6106421e844901ae466a092c03102da13c409280ff234d269e0b68031010d26961cb820a9347176498349a185ee081a46cc8d9251e0fda4cfc0a50415267637a905e9337396467886531a1d1de61058779133124fe58c8bcf17c60d845e9400d801a24fa3d0c00d0f411806006860081170034045438f801a0e3a4ccc00d1c41265e00694d08fb300343ec418b801a062a4c9c00d166d263e0068ec4813f003404f45c5801a1712351c00d0d451a8600686a0931b0034a9d4063801a018a4c5c00d226126260068cfe8d5300343544987801a501a089c00d0225261600693b6930700349d04925801a24924c0c00d255d1d1e00687468217003408547a9801a1ea2105c00d041525fe00686a31bf525f660e8c1b177e308c5fc9257184125ee00687a1086d25165d7894492f30daca8e4977832a435a4bac0df058525a62ec8968907f20fc209496f804609f24b5c013270907e6009925c837306e4493400d83f200324a8c31b12a125a617b92f892cf11143ce41b3805a229c0d9496588be18b24b1c333020d258657c83651811257e2ff862880b706f402d495da9ba12224adc315067a0e224acc2f72a7925462f386a528b60b724a5c5310a660e2a3c9c61716cd1616a2983848b03486401f94608aff39e42ee937d1d5108060dc84d883f315fc2c28c31129616142c0895512a20d5c0fc85852b1e08043c9879b9456335c58e836918f51e4e3cd8793248d25462c2858112aa08044a88bd71dd6302a100c79b0f26530a0fcc94b03f208049a34955986e156c6174953803a023a4a5c94b0b0216142ae8c2e92a31e6c943494f828e51024a6c3bd266d252e2c28b5a929308641b487a6928f25146968d230ac62e6a4a2c9411742156c5cc49418aba15a469346d7924632522c2c5850b021b5c24089409287316c35b8c588daf1b5c4a0c9411b82124c7654941893a12446d646d78b5e16042c284830dae005420c84570daf1b5c750849d1b511b5e24b84991b81039610a80e48aeb156493e413f827e44047e282832141137e1b7841f262a0d443c684de830f1f2426f857482f70df4a6d408b802a0074052808b030e05ea364c6d70d92171a49fc3db0f9a1a8a49ec0d501b204aa49dc30302da3a5a49cc5d9092e1d643ef8414926f06b43a494ab074619140ec936c92473244649855f1939246e056923a922b197c3114909aa320d52482c56525b91a163dc868491bb05140a38250917f497caa848b7815a4bca3d0c06f0f4122963dc9342913f02bc92d4867815a4d8a42dc7c52985215632e86512679214e86982f7216d13e611287c5034613e42ef484f801e37f2415c0d9005520560d1924e90230f0c96e432384020c8a407c213283120063cf87910e4d039605f81470102101c07246238aca5352128c251284d188631185990c411806300917884ab) (ReplayFast.packedGroup 6 0x20c0a78027025e0d5c9468ad3166f24bc5364b19a32641ec4b4914a95ab32f468589a919a52b4e26384cd01e61a3c041814f004e4a3443b85251355283e1498289138e283c77c4a4fa3263d8c22291ae938f0a4c1448fd4935710cc21a826f8b5a09ba097d28d01e604bc12992150b5a16bc0098015086e121443b94ff02ab3a3c536412fa51a03cc4d5812f25b60554418887714da26cc1918ff105123f32097d28d24e604bc35d89b31fca28044f049b393660a4c1439122936745a4145911a93574a34a7a94ff10ee26ac96d8155106126ae946804924165144497487794660f5414589e8804f053c041928d05721a3c07984cf099a131c0138b3710ee094c90a89a58b5e25f600a848490ef4a3459b897b29564a3459b897b124225e443b832312fa1b74a368a7100260054896817892fb3a1c281497b89023894241487792424a34939804924161aec59b945110ee05e4538832290ef29b4411801a864745a47f2849b22c1053e041928d0d221a2c15c868f01e203cc15b84cf099a131c3ea8e3707ba053c1918357031602941ce827b0f5216dc2de892f0dfe29b428b86cf946627a4149801a86474f4c3ea928d026e149496d8831125e53d40d4ca6d02f328044f482930a35053e04184c70faa4a3415c84cf004e2cda041c0f50d221a2c15c868f01e203cc15b84cf099a131c06f814f07be05e40d4897b0266020c03883231356027a041c0f301be131c26684cf056e03c434782b90d161a4407a814f02f206a44bd8133030a47dc0a98163059e26e404184fb0d9e265c85494790d76529422189e08d9f0dc41ab85c90d9d1cbe4dc872f059d1b3e43b89b324ee25f2041c2cf1372016436784a714f2020a4bdc3df0a721bf43d4897b09fa13eca3c81d70d7627aa4bdc53906ae0b3c36784a712f601c44bc813f0c1e37fa4bdca79283629b4172c4ed148d06a61ef82e502c604cc0a9824d09fa04dc4bd81a9035a120c49789a500e20d4c73d89ab8f2e26324d2c4a70d9e0b3c4dc8a79296925ee2e492d300e204c453c89b285cb07fc1ef94cf0a72057c37e8e7b0f5201c4a0d84ed2a4e48ac497417987be05e41ab82e5065614e40998371014a0e741cb81a104f626342d78b6f14f2492427d887783962f8c5e9951b17bd0cae1ef815f0dfa082c1ce87a885cb0f7c13c89930c86293a0bcc7d507be05e40998153049a02944c984fd04f60cac1cb85b7086604dc27f8a79125e0b94643432b87be0caa40acaf115ee0d9c583417987be05e429c832b82be2694916417987be264c0af8538829f03d4348868b05721a3c07880f3056e133c26684c702f2053c1ab838b070a0b3c1958137102a4bfc43b8b6e902b0b3c1ab887716de20544be48778a4a1cbc9f589b88e5f110c35cd0a929490cae1c2838b094e1ae41ab832b25fe2dbc3078c31186a546c60546b98d720e2a041ce0501051ae625383570d72365c1b0860f093253ea35cc35706c2062c3078b6f034625f21b0cbfb186226a4605432b86ae04bc5b790a90c01053e07981ff124253d4a7f860f094e2b4c49f81ff29ea53fc30784a7124213f40fb92db2576053c41892a113720cac3298f2308865292195cbf518320d84630414f89fa4b6c27d814f131e0caa307c6011e42126c222860e8c033c8c22294a483ff52a40ff828b214d07fe7d682851f9905e607a86910d160ae434780f101e60adc26784cd098e090c3ea8179070a180449f8b19040a29641ee81ff15a61bfc3d489890df20e741cc85e503aa0b944d589eb17ae289c24a916883ff24fc1c2897909fa271c51380b316ce2b5c5ab8b6316a221dc5a9417981ea1a4434582b90d1e03c407982b7099e1334263897b071607fc58c820514b21cbc1ee82430f521be41ce83990bca082c0bc832c83ff0e2c1ab8ad503fe0f745398a790d722dba56ac38b15aa2dec2db827b0352062a5bdc38b15aa2dec1ce818a96f70d5c3d48df716de29e428b843296df302460d8c2316b2159c0704ad584f216dc3218ad50f5125ee26384cd099e0adc07980f10d1e0ae4345869101ea25ec3004ad381e6055427e92da92f725ec2f284fd065d25ee92484fb065d18063ea8ad314e60f7459b897b0b6e180413d839d003a488c21a497b87ba10cc4bd839d0a2e1cb259bc921163b3a3c4bc4a5984f209dc2d78a58840b16b42db8204963316f42d88204961f33bc67a8b890ad233bc96e8cca95ab09e44c985bd02aa1bfa569ca7929fe2a567478c1a94f31aac4f48291146525e657d8c31186a25e460545fb8bf61bfa53bc3ab078a2dea411c82319660ee466c4a7587865442539c27904ee16dc97e4a7194e2334c1dc8cb094e30f141d58cbc8d431a84354832c94df0ef41e483cb170d29b6665951d19dd29ae10a8a8e94d30d8c54a400d87b60034350850294cf2a240408b5894cb2aa40408c2694531a845144205a61210620fbc1f7040a063a531c0a504f92986600873118b51c463d9871094bf1ed43d58d4e94b725fc28145dd8bb21774a4290fe94b3005420c46f987ba1ea43a386f894af04b40154a53a2e23d5422091768227044c27741198232140a528c20b137f04444df43a78e920e9a509c01d1425293e1a387a8933b1f244ce4a4b80da099a523d527125d291657d8b5b023e2f5a521cc251852309c5ea8b591ab2308a519ca3329c6)) (q (ReplayFast.packedGroup 6 0x34cc66b83c7173d331e5ce8d31078e3352659ccb3060a0bb48304cb3a2920bcc83c4a5f8f6218524b1c8a72435219e1e1886692830dac92148d9807e23623a1c567128112a61b584a88633012418c42d98e860b62337c7b314bd155e3378556907b0f844b1418786ee061a356c6ad1079043612d810c99630ff4ad84429847210a231dc2170c7532761e192a285a749fc1694c91860a0c1c836408b8142022a4a9c01512a528fe51f8c3086b72f5c57d835b17d5323e0c993f890a30c1c17890ba8d1b304c5ef836516051a26344868d0e59041e90d8851020d2dfe66c856916fd32265eb8c0b06ce30d218cc3191cc636ea639d4cf099d318e2db8bd9803a49725e7cc1318b20dac581496192c22f525dccc311c46302a1d0c11504150b6616c83a0947f28fc61b4baf8f8e1c9a5d3c49522f528de51b8b08974b32046398be329062dc25ccc2111d06392c3748bec8e171eac35b870a97172f7c62d83cd16c5046608c832c94ef159453b4b7ba5ce06ba59bcb371e062dd62468f08966f126c2478f7e95ab2db463c83c7191d2b4e2b28567170d29de3d7929324dd29d63d794488def1bdc3d446578776195a539c21707824352538c7c10ee529460248319242909be134826f04cd26be29c84f52835146e28d875b1ead26061ab951c87db08441f648018dea35f21f3c7b707cd1b2633386690d922002365d3790d951d1e12d8269021b04344c046cb8d961d9a2aec8310ab91bee34c8e5728351a8e2db85bd0dfe1d1a2aece570df610ca15bc7a90d46521c15b4249849226bc5c9855d1a0d291e6148c230ad22d624dfca6f16d60f145b949ad8ab2159c5b046c78aca1b1a49dcc29078a302241ec39b022a0b82141d1271ff60a0c866476f8c3623f23b2cb0318260d7c5f747618ac21574677474b989e15845b146c78ad62d8a2fdcafb186a30c42f2d443185916965eb8bd117b22f7c5dc925717b9133ea628c0a87bb0f741054003804a000c3b7423f847e179c3648252899b0d4c1aa83130719131e009801d245e482a21bc5ad0b6e4c2490543a7a8f220f4143828d21650cae02c876083f3094c90a85ad03f10c8e7e682891fc90b96018893a857309cc5fd415982b21d942fd42b78c821d2a140c64304f1081653a8a7716ea0ee45c341ff9e760a2c77e41a5a2e23f9c145911c829f0a347f84097851e0a447f2405598124cdc6114027834a0adc347802700aa1bd43e384cf099a131c07980f105721a2c07a898b012e4a340a78253242a16b42f380130e4e10dc1ab887702ab3024a8e8c22829f0dcc4f8831b02a9025e3e3898b03fe025ca3c952f0e7e1cf44d683b1077a32c204bc7c7131607fc16786f507be42a4a528443137201c40a781fb012e0d520ffc3730db227c20d2c1a500aa009c3e382b727a638dc1688154834b131c138868f004e015437a87c7099e133415c82b701e603c434580f513161ca4321827904f626241cc839d0656007495e843502aa29441218a79040a1b1c27e81d5039640144f581ff17ca4d6c5ef415586e61b642d240558572055402a8253242a131c26680150b5e12140d2928d004e133c2c2828082ab069402a928d004e133c26684c702aa0d5c1be921f06260c7c53682e5064652ac52383a086470b8c38086bb14e22b54329919320f646cc6d5914a85cb4a3426387d5125d05560d28055004e1f1c26784cd098e0ae417286d90a6a4a349748a6d02aa25ec9738323295629c2172d28d0faa0a060aa853525d10696347805501e64a3426384cd004e1f1c15b80f10d1603d40d288770a4626aa0ffc9eb071d069694682e50d9d015601384cf099a131c14085e5056e03cc07882b901ea01540d2858503fd06965ea8c0906b22fa202ac68b0d1e1f1c2c283a709fa13ec39386f30f461bbc378843300aa0b744df81a505b5179614084cf099a131c13882b705721794528cbd51812308c60e8bbf077a49922f2c28101e61a3c07a868b057203c415b80270f8e133426385e507ba29441c1818b073a2842528c5e514a20b9453c84fd09f6015637981cb00a929461ee839714a117965398a5914f10db62f2841880ab2f6c5e78bb900aa2f62140c4cf099a131c1b682b7057230246118ad3266e0a0414382891f792b4e6048c23183a2efca45870e93bf09dc509899286db009c26784cd098e0db4079868f05720b3c1d386b9088626e429193ea8c1f316c99b8c188c032fac6158bc100aa30b21d3c4a70c02183c7d5838f98624cdc605436d804e1f1c26684c7056e03cc078868f0d1603d41728a7914b213f436c83dd065e0cb41cc8a1085cb29cc1ee814f073a26341c78a110de5053e3d089df0415020e00b8160804f133c26684c7056e03cc34782b90d161a4407a8083251a009c0a78253242a4f4c2d685af00260054024843724ba121443b82e5049a0d5c59b42e5871a28220a7c3df251a03d407880f3029e2dec1b68539074e1bf43d48ad300e20b94a0d4ad38dfa057c5694b7ba43e0c649169586874f533c536414fa51a053c0af86fd074e21dc0388ad386a60c4c34c43a7865638da0a7d28d025f26ac367402781064a3434882b90d1e03cc26784cd098e053c0138163025e0d5c90f838506260c7c569897b074e2dbc43b8a6d25ce2b543298a7116332c648d94b6fa8a2467c9054ad3898e1334267868f0572) (q (ReplayFast.packedGroup 6 0xd3615a83a50746191404b84c714a210e41918e8f136637cc918887f10f62394474834d1cce3d5c28d859c869b009c33c8b59153602b41a64a398db20692514ccc916d1057651c8a9880e705740394a098a2a32b21f0c52314524fb206cc49b1ed501ce06c807284ab09545cb41f587c22b520d2ca69034a07d4504892094d31f340d281f50a7239ec22a82b5152a009c3478a690c8a2c72534ca0f1c6a29a2507c9e5141e283258ec1f5034a0ad429c8e7b004e2c7254ac1a503ea14e473d8e1a951f159453a4437951e3fba0d2c1a5116e25e20d2ca950d1e10dc50081a516620a2c8c284451ea92cc689084451e7110de15a86910c8a115421b4a9583ea05540a782b503ea191454a40a38146121a30ac7b70102185258ec92f14d32bec5348c3496232d9c1b18b52951f3bec7f380351f8617d45474ae19d0e2f92547cfef13ba3f9a545cc5b2a3a30621decb3518320ef45f24a8396c60f3c62d496d962225b45dd8b1e92db0da41b28ce0916f36e445b84990936460245bcff1092e3fb2369c0b101662a3c99b8a8a8b871b1c81444cd89de02848ae434d9fde366c7f443199fea4494145919283eb1b4c1a688b70d1612fc01382bb1242205458e85c305620e9c18c831b03fa07d410181cf099a2a0c3cb923704091b4e45b814e869b1b4c45b8691097e009c15a83f508aa07c40f9814f074e25b49508b31150638d47168b7512f64b9c9ea831b069a29a45704b75943e05b47818b751dfd2cc693986ba950707fc716496d874e25b4a5582e71c6a2cc2173c2e71fea464c24e918e92db25ec49746d3916e1a3c36994cf029d1b4e3458691097e009c01283f508aa113c0f983a712da4a1c36986ba92db0e9c0a78a831c2625b41a684df063254040ff4b1d9242397c40a46f98c161be245bc4bf0faa24bc58e84bf0d2222dca674b1d897e1a4445b87d516391b4e9d685e70da522de3ea8455125e0ad4138802718562f0454e8c31116e2d6a21bce8f056a025c9e98e37086e51ac9a2894722ca3fb4149918096232f8c640836b16212eee1b38b469673459c7a59161220600d4a224b3587960f145e94b3199923a0a2e1c9210b860aea534c36314d22fac5f7811d17752a161078a8494f708741098a7a95c32d9c1db8c0495072b8459c8a83166a4ffc5984cc9879e0ee45aa49ff876e33220ffce4d03fe27fa5bcc3cf07722de20ffce4d02da07fa74bc6530e6229da743c3cf16a1170e2e1834c9d072f346038aab188654c462d41b99fea3ff47e281b91df939e61e583bd19b136e68b8916f093a3f9a6abcd5715ed0c9e1938db9065d35e66048bd506ce309a1acc3591af139de62c8c1306ce2f7a73ad2bf13064a72737c6d927a939b654d80ad16b1398e3298b089cb7430c7f7435380e20d4a72cc0b1146539368278f99051641ea29bc22b0a6d38fe03784ba89a7009c2694e39a9da0152234cbc7186230f42348c4e86bb309c5f4835d17a9181606c935886a739ec21988310c0a0d4a71ac0b301622a226edc4711b9620ec0588dda9c5b2c1c5818a7d15ae2bf48b680ad2afd38a635995409c4319d47104e1b9c362be2709ce13186a38961b18bea8957308c5df8bf9185212ac5ac4e2181b60ac270fca7d15520dac54c4e1b97d20d8c6134437886e38dc348868b004a179c18d841f0df1318e1528d7f0576137c13c8c6304ed384e5818a7d15ae2c249ff8afc883f38dc20f82ba9aff0a946bf4df38b9e17548c249b3806a00fc78843239fce45841499170829f26cc1918ff0812f025c6f9814f218920e672d8cd48d87044417041af872e06ba35ec2c3057603c415840979be6025c41c459d8d86167435e46278bc6189a706c0492415295e09e8a5697cf09cc600435997ce0d62705d33715ed1fbe154932c82874c4493e40918bfa485a019c0330122015c2fa88e711da483c3f7825f0286021215ec3db0579381632f94149b5736ac6134e018f923802701c5fd0c5138063e382c293cf279c86042df82220b7a6f9cfe521820a448b44dbd9ca636f2669c565277d044e089850287c337cc66983cd16f90af61f082bb857a0aea6fec28d205937eea4091ae9bf333d466583c7171137dea108c589be70f041df8b929bcb302c6f0d51d1861374e298838c82cf17442fa8166874f42a41d342bd804e0af2429d03310a5373665990ce9b93372480381bf1f3537260e081bb210537160598298922b086448a4dc18b5a4c0a6ddc2df0cee17121d0c03f2609044608883a095e725b457d45918b222c0a1accaf306b22bda6d6c1a31b8916462c88ad69b572f541b48af88b232bc457a85911611287e50f8a219442125424d9080890318f424046a597a654745ef43dd9916547463c42dba7761a9408ac11502220f7416d4da997c654e45ea4d99983630cc30b8c34942f121c31ec63d142d362e31e86411421198e48b88f30cc5205640a8d8b1b2f0dac9584d8ba1b6305a520ca41070528d64c58a34990b0f3c1e18c849a0f341c60a4d758c2e30126b9c783271528de51b8c189adb0e5c70682e085a71bd41694d27960a349c60a4d598b6e16bc3144a15942a1ea204cc0991ae5355e57a83af1611355632f93189a9f1e4c5b24d3196ca317c62b86571805349e1b58c5c9a0f185c60b4b9d973a33546948e1b1a6125063db894099ff30341b58afc973f) (ReplayFast.packedGroup 6 0x3e1a537cf6f1ed2125477f49bf94de26fa578cbe515e22f7c9858bda833b067428146d787920f2c5b445a18b422b72356c6d70d59248e2bb857b0afa34da36bc6d71246156464f4b819c4615722cec59d17bd2b563638ad516d12dfe3a1894517362ecc2af8bac96e315942b58b7095db1ea4305874095ab159c62d494795aa2f8a2a3c54705da251a573d4ab073e07f44bf42f395ce1e540de82f31fb52b9e86682f3228d2a565768ae68e871d0c54a4b77814a35b2169c37305a519be2c3866e8f471a3c3d14b758f625532157c63f055d1226053848882e30d8c0b84b6f841e4b3a5b6c4b316dd00363e6800c80071efc0014a7b95c251ac53d49b78fde10da141c283136d2c465888ad696732cc40e081bf1f2d2cd691e8f5e937f32144df4589802a1622277c19f03a906760e9819d034613ba598d06722ca06f47f24b1d98b22fbc1b18b02886f10dc3d44b0f8f861dc253dcb51076e2f424f3c44f0eed274610c8a7a85eb1f0c97342af855e4982141d53705050bb617a82ed1bad1bde832887885fb1bdc17c82fd13a240da17ec2fd05f6411a37bc9e71922431c184903485ff1e3c37b42f985fe0be4180907c95ab2dac1b58ada952b4dec54a47a5a0ee433418591ac84cf32a43bb826684b31ba40a382590a211c0e3d284ba8bb7176c38190dd0b9a4362206c5cf08192b4ea55848685db0c1c1769152952f0e043164a959a5a15846a44a878f064c4a318c631150d29a69f98c60823304649a28a288d4f08643534a0f8f661a0a386c7b50e19283618a95728c5718ac797498d83fa07c429081128e2331dc63c83ad16d918ae86f862b21e915765698b7e88674ebc26b439b8c2e1a046f5871080d70f7c219855d131a20c421a85b900d60e6a1e6c33f06820e6c396820a876b51341e683b517250f361e683b31979180e6678d0f078e2e3a04cc02f221244948a1918b231a015c04c42679cae099c301806909750bd6a6f90b5141a123c50782f5228920ae30b8c829003200428146af87be1a6435784b90d510d6e1ad81128cdf19bc3d787b91aa5035606a882a949729142fd45e58bca2bea51fc3a916ed28e67dd857f20111d2e4d6874a8d6313d418a86b09453530419643bb87762a22484c9090709288e32f865d1785281e0c28a06941f46848004a0da192450c17a91948737082c1cd82de94034b2c4d98dc9088a42544ddc1bb204d066673f81988bb71c0c2ed85d1239526ce7af918f088a46a24d3ce3d1db9267ea0f8c5e8f47117c0e646ad9246328a34bc1a30aa109a634b82688a8f1e8c2a3426984d2292c356810c92df045ca81493d912e128a495c3d92ae90eee55583bb152d246e05780e68cef19dc35048518376353a400c1d910a51e8e42890f905da456a37bc7970f3e1e8c37b4115822a0b723cad0cd206e06f47d746f39bf22c3a378c13125591bbe247849b23c91b7e9458f6f093a3bfa1c7c92f071d185672391d9237a110c8e544378c860e644b7898e82af306c3298c28823b047429a8156823b055c08e813102ae4ad408e412982624ad208ec4370c2a04743e08157275a1dcc9ae873d127e53d4511812886c352ac3ea934486b707f41cf411d823a14bc0ab411d8c2a047421b868f02ae009c1ad89eb1c6a27921add4f519124b4c1688360823b055c297811d06b638e208ec027056a0d6c54d8c23184e306c08e8bbe8d931b2467183cf17011b261e283c317651a1e10e891a886f1a3c0138679086d185629b8156886f22dc1e88a01086d171615d868b056104a615d868b0251164632986c0845b08b412644e1927a269a1eac0a1133d04a609482b086b714cc0ab4359821e1712172c7070b9a0b92142cc351c4a2bea0abc1570a5a0a121a6c9e91466127424d937685af10cc21a85b727950a16142868f02ae009c1a6843d09860b5c4908e1f299e0d4c72c434f85221aaa1a6c157050a132494494fc860732b41a9852712410a160ab852d02ae130c1428027116e306c16b8a9d186a302c57d861518550b5e9448156850b13240ab41ff8dba48da0dcc30315e106964f483d5050a1aaa0abc1a503fe1bd43e3834f0d1e1c9c0dc84e102ae535c0f983f504061f1c15d868b05620e644c541ff834a1a3c0dc82d706b61f1c9ea83591ca227c41a682b507ea11549e981f1074a16440ff8ae1079228a21adc1b905ae0d6415a83a70c8a24bc1ad42d7916e06e416b8de48b3b304c1e08c5a85af1a3c0d282d70da20d364f8923685af06943e384550cf21a3c16b8ae1079630da0dcc68f034a1f1c400868f034a1e540dc43279852308c74b8bf885732f0415c8a3e83730c9c34781a5037214341a694f7146e1a3c01392e902ba194c0588a0c864f1a3c0d281b90a1a0c9c545451b99b2547469643278d1e06e41a6832702aa194c73343278d1e19e4536832705ad107e74591870eba46021d1c7b112550c9e733829314010b5e8b391611e96111459c41b98d1e069401380250a1a551436487c714720c9c1a687270de227c41fa81f1056a0e8c16b83a507a2283c0dc83e1999230a21e8ce3516b602b454e42d78e4e107c71b864505ae294434383e08747009436f832f074e39d44dd811b125e2d6c6178c3107a230da1a6c53103490c9e0d2868f0f8e1c9c37886ef13e21bcc1fa81f12a8a0ad417187010a620d341938e37029d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d4299862d25520acc1ed852f0a4a027c26881f725b64aec08984bb035219141d288770769044e720914f0b7237042aa811283ef13d42ae84d10c5a290c00d89b30966153c5bf41a9804e18b400d8a4280df08a40d481330a6a14bc2998525030a027c0b18027068e04dc96d81f70c5a0aeca8f87d1049a01bc418914f0972152c21b89bd09e60e3c1ef89e0849b009c316824d13c20cae519829313d10936013862d01be093400d94ff06550f7e4978551173e331c5bf8617140247bc8f49095204e52f48e2438f85ce1bcc5278839266e508a1a3c229035204cc29a852f0a661494013893f068d06a60c292bb09fe1aec09b85350a5e14cc04f80270c5a394426889bf03510c0660d8bbf16b230942fd8c2283530e3c0d488b71af228cc30a83011ade0f7a0d4cc8903510e3e259838e860305e435583010c29161665990431b99061607981848abb1b5c5704307838e07241838dd6835f129c35c82cf13721bdc4934185830a06ba2a5d34d05623884656451b8bb21f7a126c01b049906be4ad81ae88072e7428d84030d9254742ae88391d9d100e32791ae87cf0f7c804902d092e409a1efc3df239212648f743df893a126c8e2435ba35e426418491f2865718b41f381551466214450d41af8a6614940d7809f0452058c013832b07b60dd41598a9704a648549ea93d30b5a16c4009801708720b7435d887713362c641da94ab06b50cae0d785250a664f5429a852f06ae009c2a5424d9ffa46bc8c88f612332126c19541af92b606ba08bc117049906be0bf85350a5e14cc114802710020af40d782b307e20f7c15e84031ad635ec1d344038ee61cfc4c983a6835f200427980270a6608a429781cd02fe14d42c282bb019e20f426882bb02c624247108403014a1d140d7490988020e9a201ce21121202943a293ad16fe26fc2014801804e14cc114852f02fe0af41ef85330a5e009c0fe8229039a05fc04f816312ba0dd415982bd100229ec49b495d8a6614bc01385350a4a0d5c2a5c6bb137e0f9a1efc5a909a10f7625386b91b6e0b3a126c0a70a96257204fc229013e093407981310fda0f720d7c3df026604440d7424d81e614cc12643dd89fa063a126c4fd08a2027c27d8229004e4aec126852f0a6a13c417e86bb065e18b46d483dd07ea1e342a98b7f15c246a21eec62d0d7624fc1ee497da2fe3d44221917492df0af4105409f861e027a4b5c94b21f6174c87e494b8ba217342e590fe90572dcc2b38ca2813f061404f41af814a06ba2c4c589204d1d16a1e929d04fa1d142a747a5971e15ac6874589a1ea0a448f743e7a95a252c62c8c1318ae0f9c30b8e7e813f009c29981cd01e2256c0bf85350a5e13ec04f43dd937e1aec2c4899b217e0f722c4c6bb0b12388c5c087a5235220ac5f14589a84642fc5f185891941027e12b83570452009c15e820b12d60dd435282bb10a60cf41a086bb0fa2027c15483a692d70af412b822902c60e14159896b14f6214c2a383a692d7095c49bc6bb074e264c2a3893710a61ab4201494ba9ce388c4a5495b8a660dc41bd85350a5e14941ab8027068f0d1c71c94ef29ce54744a5cc0f182e341c46043479c720d1c4a58cdf2a110d1e71c894b29ce388c6838347182d252e62c8b631826315c30b8b98923312745d04775aa3a37da3b3c2931f751be6a118bb90c1e388c3268c148da7194c6e245fb8cbe203a2c4c6171749151e105811116ed13366838d4f133e084448c886b10be504c9c68d74880743348a390771ab646a21acc21110a90d1e2c988c111a62fb448b84028233158c2b48c4e81bb0834542400d8d7604642998531071a1f341c48eb5001a009422f844f0d1639442f580dd12b60d641a086f881bb003408c85330a620e34290852b1ca20ad41f7868b089e117c25f80dd056f4a7c27784cc81bb39441c4838d0f9a3ad408d83570b1225ac06e82b70f520d1c10584cd035a2dfc241854715e1133613b83a6856f17ac1c687cd1d6a00943cb82b70df22bb424085470b490adea4b83a6801b003408c85331ba5003635d81190a6614c41c482b507de1a2c3e6852107b612fc26482b70bf6140c00694b912fe133457345fba4960d04ab942b78a6614c429082b70a0625fc3699325125d0ade29985310712148428186d3125e1f542a585fb056d1b4e0eb8357149517ee1a3820b26a248541d345bda32a450c17b906e898f1adc5b443ab96f227fc5db436187560f14603423592de140a103c3b7079e32fa08cc53308be081c2f58531097e13240128119046a13d418a813b025a04f435d87750576034c1b082b10faa24bc639436185760b6615283a6846b04644a583df08be081c2f5844f0a42009419694cd05aa0d043b3869115da28a208cc2070a62148425f84c906ae046408d83a70faa24bc2fd411986de0e9c3ea8118840f547ca0e84c712960cc415d868b0d220af4189831d0a62148425f84c905c610f411a82d90faa0a9c103836114b5081e1028c730da6081c50f42d992960cc4171843d05b2081472683d1040f081c01f8ff4898f1a2c34882bd063a14c429084bf09920dbc15a83ef0b7a25f471b84c706c2282c52d497daa3e5074189831d05b224bc15c45bd92f6521c3d4898d0dfe16f42d8897c931b16b42db897d92fa482a16cc361073e0b644c64b9780763bd25c9cf8d092e) (ReplayFast.packedGroup 6 0x12c03984c509fa0264035836f05660c7421e80270c5a147c3008a7905ae24ba035c09900de0e2421e80270c5a01cc3e784fd098a012c00c822f07b60acc28f806b013e07f44cc8775243e069204fc019045e0f6c03780f103aa266204cc52d00e703c4159807306ee0df400c822f07b601bc4cc939d243e148c03fc9df074d01ce025843d003208bc1ed806f004e14e403f8389135e057c1598e570d32091408784e30ed6261c3bc83f100e636ea03fc43d09fa009c316804b063a29e400c806f087a04b4012876b063a0acc09d831505c613d427e8539004e18b4025822f07b60b5428b8e5704160fc403f82cf0506027c49880a70e96026204fc0250bba295a03fc993073a029431f92a6809701bc2834019804e027c0e6801907e2010c15980490096005c00a801302360f6c06f813909fe176c25a813d098a147c19f827f14f230945df8c2716b2033460e86510f6602cc77e80c900fe37fc7fa413d803201bc08d8013002e012c021804907e2027c01381cd027212d41c482b3002a08bc1ed8539027a1bf40af8e5706aa07dc06886af09720f3225ac35700de0ddc38c85230a5a0584266843514f212d2266c2b3045e0f6c01385a9060229e425c80a5074d12d6037802715f230945f48c23028a030219fc4c503ef12d450e409f87e20acc0248015045e03c404f83a703f609dc99690bd13060c5419f8114813f132c07883f1056601240258017002a08bc1ed8027041604e427f83a703ee19146de892f013d12d63c783a68033006400a801314ad04f609e89af071112266058afb06ca2f5a121cb3d14a9054690380e681a7090c0a8827d04f6034c4cb44178d1e2592201c2f71b390f7e1528c6327a50d060c68506811f005c00f808e864f2b7c2b58b2e85c31ed43534099813211142bf8a392a0e0a1c8584099a9c202644f2412f9072194c382407183ae01c208cc32717f20ee4614404f882e013a038c6bb00e204bc18982e105660464260843d004e36f404f928d1b7a0d04541892f12f655cc6648d31179a17ec5b443419ffe41ec8d9914b232602cc46c409f804e30c45ad8bc1013e30ca08cd28d004e0c043678b6d023212c46cc899f079e071a08cc027125e30c415c8b5b186e30ccab981191ca63b3a170c12f251a01c41ab82bb01e203d414e82e109820d0401389eb0df246bc7b18fff221e376c8c943418576009c3e8806f07160d0c0d4820b091224bc4bc42e181ea009c3e8806f07160d5c268851d080614e437e815f0b5224bc31e84b4825f01c4171806f004e037c196812f045e0dbc1598341087a130407883f1022219dc13482e107be2dfc2c4894b1b7a1c421efd4ab0e9206b4322854726d61aaa1a0c12f05660dbc117832d00e201bc01384d101a20fc426683df14f20d0419543df804e0cb48fb84d101a201bc1d38a590c8a151c1cc86ab0a3213c41ef43418a8e0b5628c8538825f0cb4038802500de009c1c587d1299a0b54168833f0682154415d80f101ea082c22b85eb0ed204ba2a8c32d05a2533401387d109a20344a8680f5041604be35e87a90c86298a038c6bb00e20dbc26584c5004e04bc22883130aa2266c40083e12ae625ec4978c1a900346bc7ff84b1016636622a8c4cb08a21314367851f1355133660d899b18522d640599394825f0acc3e7832d004e131433b80f10462044417080f1046201bc1d385470732147c35540718d7601bc1c584cb098a009c2668451062615440388699025d01c6200807110ed15462a8899b20f646cc8a58fff0fdf464c48591aa899b01bc1c584cb098a0d5c013832d05a20d6401382051bf6133413883a68fdb52bc62447e99e0a409c221900e8fbf3d948ca844523611e3e321827a8eeb47fc94f89928e5b3e644ed8fae8e4702cc08f8f988e233e1487b94a322251c163288ce68def0864ad046f38a3e4faa36bc7ed13261fb44c3462b867e061410543df8a0a0b8c01380df09a256fc23d925316fe0f7c315828f07690f764dc82cf00b20f7235fc6bf1a66193c69746ab94261fbc50a827a8c2b43d422190de8bbb01bc013844f09a201cc29c414d93e62ca40a68b1684c317d4130451d8a3a05522aec309143d155653182b08aa34e644f0873f161d03360668bd481df1c4407783bf147d153e59b8a6e84ff09fc60d44b5896a0d1a2a5c4bb068f029c1a3872c84ff30d46198c2d2a6630aa126c7230e3212ec50880a704990296052872d0c8609fa28ec7751a0d12c66a78b5886b32d6460e8c25181253b41ac8c1a853312c44238298886f177493843dfa32e46a459a90cc876b3e1487b91d5247a47ba1c7c2931e4d0d1e2a6848686570b3c25384450d7109362a68a16845302940888397143107dea358b7a83530ab45164185814a0e5ca4e82de826f0bfc28e406f861e01ba095c37526ba1e3c1fa41138e0a044c8e585d32391044e2e585cd239903be91a8b7c819b0f245ac40cb81962dc441540cb992a1fa4649409f84263812037c185004a01bc10180cb019a04ac07792da80df03cc11485350a5e14cc2928185013e009c03782b307ea4aa4316878d022604dc67c92bb09a206a40fb864509660e9419584aa83ef18b42aa892f16fe36648f78293204d06a6013862d0352453c0e385551b322dfc8d441a9804e18b406b801b1335044e114818500de0fd43c8878d004e)) (q (ReplayFast.packedGroup 6 0x4a341d345c387b601bc11782b301e21314060802718ae16143e4865101e606943798b6301663c24222900b09f651ac2e18c5a834b19144c982811d7a06943d446f388aa012c6e746998182009c2628c570ca20acc81680b316c61a6432286ef239213f46e78a588d331314060802718ae0f6c037822f056603c42c283d50d7116165e3865f0ca22c0c9618c590c2e37b48168bef016614e40af8b63130e30044c98273227512e63d1858a87ab4a3407982b30b160df434c93d3012a21da060c2b3098a306c1ea80271866394c6188bc10cbe01bc57d8219292236640bd860d01e608bc06092a9251a1a6436740c185661314117806f004e30c45e08afb1866197c10c83d51ca652449548d9906fa03045eb43d580de009c6188bc115f6355461940c186ae0acc262822f00de009c1ed83a709724cb41ea804b18622bec61981d70282291406044b985661914adf801907e203c4117802707b612e434c811510a61c7c9618d990b091a6611783f101e20f6c25c81150566395c037921504a6004c2d684390d32148c1c446d38a5a05c2358c7390ee51abe357928d1f751abe1478ffc8d571aac24a8491204d1aae80d849d23c11aa634584da8b230c2c2e986931112229c48385908cfb1124379412b845604aa076c3cf0da501a603480ec834b1e7c0d240dd84260372181c35706050c8619086b08cef0ee474b46438426159c059915524f909ee1ea827a8c731ecc3d68d1088bb0834107821114fd1016a968c3c873b2ce45988fed037641a2046c04708ba02321afc35f0f6a1edc666435f9a121ef466840d386be1012042c6af211242741ce8677208e1aac04283df2099021631c8677208e1abc844909d01a63c7c26c909b0bc6021432184410e0918e63579089213a034c78f84d92136015c2ea8df501be021433b90470c86105c16180951f4e551473644d980ae00d42ea84d9088a17d443c94451bea092c31c920f0cfa0854a39947e8857178c4af40858cee411c0698f1f0d5e422484e85d5087a117c22789112136423443c85f300b22214215909d0d5e42242ea891111061fc401a89dd0c720214125867d042a3634100904d213a0f7c35490588e23037c26d47059c064232321c6430d571aac82c4643a13a190c357908901a63c7c347909b088a427401a867907be41341ce94448d5f42747d3928d0d5d034e0698677208d1be629781708d5f0a4482346438c86411a069c461251a422406986a72136011484e80f305864904a948093211a212421f899a81a74274946908901a60e7624d8fa681a71a9c84d867901a610f494690890d5641641ef904d0bea0e744ee46aba13a1aa61458fa681a701140139529211a254c04780930d4e426c84e8451211210fc06185af1f4e39b4069828b20b11a9e347940f01e614d441b469d88c2525233bd09d0c870a3c83e463f8b5a4972317cb0917ea0d8c6304601a2961d648a345c58b8a0b0a20fc41f22d645943ac9168832f1ccc16481968bf706fc2fcc03f024e4a3c91845e588b211422eec56b2051073e53181ce8bb70a9c15d45b98b72316c2af8c308b7315644aa45a580de0e321a4c5d90d810456354811482230444148828f1f890446887828d1f9500ae120811106922714015458984da16e4361457f94260f522aac537057d15462b0889c8a8f4a3408e451989364dca28bc313067a27ea277c04708ba4892271c4590bf1134e31692d702391346018830b1c8513362279354896b110c6cd44af808a4892241c5e31c0511a6137811c88670a743a84407a29a3f8c149915e879b178c2fe84531e850ed62088911172d0e7601f803b1f4d0d567f089591f490cfe63a862f18fd0c5621984da85db2fdca8e8c0085ab118403142c181022a72122c30d03ad082e2bd85791a39080e43e923083ef04ec72841cd8e7a1f143b841a5840638fa0cfc1fd0342155208ac3cd0229066607980452a510036013800c82e3134c268413d8f5e08642c988d3116a3b7448b881303021ba40968da51182253c1608d5100fa17346cd80ff11dd04e634a80fd140504b60a393fa821f085c374836b1d4d042e4508a5c814f0dac0cc40a5842a02043db836b2a8e4ce204fc0bf248a101c3fb4099920621cc3ff8869095e03a203fc8d522d9006600c822f07b601bc078899907b608bc1598775243e0e9a025c2b3013e012c01380990b0e1342025c09f013201fc0258019045e0f6c03780d11332306c2d981d5273a30840cf855904ee487c141409f89ea01bc03f809f0a620e2204fc06f00320f6c03f822f01e22664085921f0b66130404c858705664e742d2802707e236ec0ea926702360d5c1bb86fb09fa13fc17685e518690266078807f0032012c1f8921f0132308c260806f00320f6c03f822f1332012c1f8921f01320acc5e385b3273a2f9c2344099856608bc1ed806f004e132c27e80f1098a306c5ea810b133216cc277939d09fe120c6dd82ec80ff04ec18e82b306fa0dbc025806f004e01fc57c8c25177e2d645f48c270cbe08343d9817111f6009c6129321183501fe265837d06de0c7409d852105660c84171822f07b601bc04c807f064251ac5068b7e813308bc1ed806f004e037c14189df28d636f42838965089e0ed2039c0730f723982039cc570f663162035c06f004e2c1462e8c5717e2086434e950a8097) (ReplayFast.packedGroup 6 0xc7414983131f2a0c7c18e80850eb6174c171805d000a022e36092fb124d001618e82931f46487400a831d0526042c1ef8f91063e02143ad82e3000a17dc1e68f9c80bb0a4c18e805d0116270477a408b863a3e8a02ec10b07be0af418f831d010a1d6c14982e31dea3e442fa800501e6022a002c23d07f2174c3608907121a20a402e88810c96001420a410b863a032206bc057006a11144ec86511be90326726828905263e4a025cf1d1e8e3e3446c8f6e803301ac22b80c9004e01bc11782b300d6130406b804b07e200640bd81190432132c0d28c3f1792042c0398593119e498c44d939f198a09c41398c512956300a0d2ca23274904665828aef15fa1ee45118651101e1a0c56b88f725fe498c08c417b819201bc0358afb0432009c61982b317821304615804b07620c049cf827104e60e9c5fd93d528d5035e0bd80c9009601ac26080f300de035c57d82190349035e90a801504a616bc2428e5127aa035c50f8e8f037207220bdc06b01e6117c22782b300de037c0bd8afb07ba1914497417b819208640bd81a5819201ac26082b3004e30cca6d830082f70acc497864500d603cc22f844f01be0f7206bce51242a094c4d28e8f0a9e05b450f40c980d603cc064845708be113c02584cb056608bc03792a90b16035c72883a7012e19144978af281af009ca1180d703ae2e2a064c04b00d6132c03783f100322f7c5818c31034a2d8c1e48722809701ac26580270096315c025806b09960acc06484df06de536c5e38c5b1a563002064c17b00961c0403584c109960acc037802716060324a6d84572846288c61e8bc718622c745078e8f247e2402064c357009605ec03584c109960acc5118c3d178e30c45f780c90ca2051450788fb120223dc42c886924c625c466282a1058a313c13995731801012e0bd84f71c62235447a8219056601ac260827f29b60dbc1c7870101e60f6c511804b0d0a4e943068beb00e206dc17044f7856601ac260817b04fe536c1b7838f00de13dc76b804b03ae539227bc8d511ea2bf432e8a0f0ca22bea1d8c84b11ae3b5a1c7c06f004e2c141d882191c62233c46d9263071d0ec60138c3e871f01bc0138b05179203249cf827104e62fc42bb82e110360c4c6018191073d09fe0bd806b09820acc013827f04320e3c18083b109ee31bc632867718e113de71888cf24c64e7c1398c028763346469f867719810c066de8300871f38c4467889b24c608646de8301187e2f24619939f198a09c4a558c508603288ca0a427f80d61304159806f004e2bec5828b091446188ca0e94e483a309c4a55417b80de05ec0858b0682f701ac298806b09960acc0138c3518ba316437b8bca821714c403540c19dee0e3c799406b818201ac36940198032160a060c2b300d6042c511830102f603043e784f728c6240447b886924c609fc1d88551273e07441398b5b0de62fea2a8c7cf16ba09143798c431a562ff20e8d3a3273e331423382730aa22d540e88bfe8aa31f3c379934516c10ec61598bc32a66147c5e2427f80d6030401383b10a3e09fa1d8c10b06024b0c32883b089ef0acc6208bcb186a194434084f712010c060bd810b018201ac15980271b32185c3288c411796154418087928aa31f3c12286f318c234ac60243019b3202cc2a88c5306024e7c42584f790d2297425cc51f18950c061388273295630120bdc10b00d60acc013817b0602366460e8651016619745df8c270aa2283c610890111ee21a493193a3273e119c139934517f10c0608583010ca2306a180c17b02164b0c03582b30d0223dc9318301076302cc816430199d2319c81693b1273d05ee06087cf01e24b0c159822f004e0f6c0bd8d9917120914180899b076105ee0bd824516b105ee5ac810b0c72009c4cd806b056608bc60e865d0d0624044348bbf198a4e8c610846702f50ec68c291af205a0a1c146913b21f6487c36b430186ae1152085c027021630920e8c22f02f7068c34b892f09ee0742085c02718ba01bc0138b05056603040bd806b004e30fc085851f1891042e0858f0c82f7009c5e44119a8d22bd2060c17100d70acc01384c5018201ac1d8899b02320c040bd43d592662efa180c06f004e308c18088d511ea2efc612893318510c069378e31165d05ee6868c6d1a1205ec68841198f920acc262806b004e0ec406083010de604621d8c06b098a0acc01383d5060105ee32f8cd280d70ec406082b300de009c03584b902f615941ea8bcd18be1bdc58444b980d6009c6de83d5ab1e069602581d682f701ac9ce83b101820acc117802707b605ec5de8bc90cee3b3c5e686170f8a2f2c0d283d5074d05ee1d8959900d64e741d880c1056608bc01383db180609cc33b8c5f0f8a069489c406b8762030426280f3056601bc01384b90b0a5394ad08b65160a02cc2b3858d11a2497c44b85ab1dde2f84601806b1b7a1a64816406b89be009c0bd94db28d601cc0db806a8d333c2422284a28b0b01bc0138aef169e2f2410c80b30ace19442c68f09205a2344222893c8973009c25c862c8763030426280f1056608bc037802707b6315c2c283b109721a622e1c279074d0ec61ed806f045e0acc07884c50182009c62b85850f9219445e385c30e0a55143798bdf180209cc1d8912a8e0b170c26280c1004e315c32880f316c602cc78484452016))) (q (q (ReplayFast.packedGroup 6 0x14194405d84f601740648f13047a080434e827a84030324789827b13820324789827b008a08f483c8201087a10fca9490708403412483c85f506260324789827b01c60d0404290670e0e1032085c02d01af21e449640c9881201d418e9037019210f4220844520e241e41e680d7023a09fa06bc68f0855032618e903720f6035c1ef80c881af412408580d7040241e206bc03520f6175406b844d01623e62100d04902160c7481b80750812013408e845f1849042e02b831d206e41ec2ea823d0cf219444888879241e0c7c833820120f2178c15f829d04be117c085431f80ae08f4026907908660afa18ed07b05223e62189d07b092e41da180c68f08be136a14fc5e10bfa112c314423d804e08f483780f31e2609ec13f8f9920f6037c72683df2092015c28c427f887a11142209079090641c213dcf9920f60a4481b423d9f3241ec148928d206d03f607e8d70845f0aec00c82be83df07bc11790d3052246ca117c28d052643fa0f7cfbf20620a3c8004091812244f4143903083830af413d41bb8102205c3ff877b27f506e60568b64836b26442d341a587fa026c3ed419b88ba502c2d041398dd61c3204ec5cf27c5022e3dd83ec80f7105483d8fa50382425a029c0052481013604a80058f460012025c02700de2c12002c09d009a1a540298005009600c407e823d06820c7c171928d022601ec04581bb02724724117812722662014442819b23760fec02c85f32926374441484a508e61f548e0419b800a014c0dd804d009600c404e80fd047a0b8c117838f024e44cc198880928ee32a48e0911107fa026c02b87dc8273022c0dd80fd074217e411789e9088a1bbca3b913a81171a5401880fd205a402c222808b0742104c09c81b510f21d5c41084f68273111414f407b80a6013418f928d02260274002804b05c61d6c34a803102721b04483884d076e100a026c053000a012c018809d01fa0c7c171807b206206ec0d287a3033601342f4841909e214ac35d91f123da049c5bf88050a76258a0cdd1f3206206ec0cd91cc834b0c740eb419b82260f6a048c28905263f6203dd28d00a6001404e831f063a0b8c3d1811301fa1aec13f81d707ba1d7c03d8ba1093a403203dc4970bf5016e2f1809080a7014c18f9001063e014c94691950f4646cc1a087df0baa001404e80fd05c6016c8d6405383360b8c0028341013a012c029928d0602069403d831306020dfc8c7419b85c6001404e804b00a64a3418081a500f606f48c7407b8d2a00c407e849b125a06e42c085f910f221fc3a9884d11ca2684201945903360fe4222807b1d4a0b2c9af41a5a51a014c04e87ef0009014e7ff82e3000a02740d285e500960f346d18ff51fee110402941a5a51a027434a8005009600c41a082e31fea24e44d9819b8d2a00c449c8e7d00a7174c34a8031034a268ca5087530e9e21e4029887a8097066c1a48341009611440f74071804e18b403843498336012c2288005013a03f41a08313063e0c7417183490ba61d6c965895906fe3daa1a4cf711f0e2e4c2ea85fa8337012c228809d0682001418f8f8d1ec63dbc0cd8d8312b1066e0dd8f0880970d040cd8f63063e10f40028313063a3e140df928d0095066e946819b068207be04e831f1eca1a540028f59007e0b8c49c8f5e833710f404e8341000a0c7c18e82e303de1a542e9875b053e0d240cd8efe86931d6c2e98695087a1aec96581d705121b040cd81391742241c77c8f05000212444428f0308b2111c3ea8f070c8e3c0214fc03f034907be0028341063e0c7478581bb1e161aec7c381d70ebe24620cdc037037604e2063c171001a135a04ec313063e101c35d809d229618048a3928d2286125c61b409d86260c7c203809d0eba1d6c8ac409d8626001418f8407013a0c7494680c722b245440df849906a9031e94680c7092e066a063d0ab1fbd027618f86bb0626101c04e91590eb630da04ec313063e101c35d875d186d014e46c8969041a2134201819313421a5407e823d007e0fe406383950c6e20a402983490bde1b92029c053013a1f4a063c6eb07ae051407e823d007e0fe4431886510c2216448b81ef11c6352c75280c70bde19ec319829f0cc913de4268402889b1114a224415882a06fc0dd9028882b3ffc0de91aa87bb0a4c81543db888a0e821bfc37f05c61d6409c914305263f721dac99f18510ec61d881bf037a3ff21d8c9bb23510e3e34a930c86ff00dc018803f1dfd0d2640d891f1d490c062e985d923250b861088e9c84ff06fc0dd902a845f06ec01b80fd0d2a0e4493d8126834b146c1fb4005a51a0c7c18e8085000a0c4c8318695034a0dfc2838f1d0f461c041719087144a4932045c5cd011506969468005063a3e9418f80850f4642642e683411e3a0c4c8438a25045e09fc631904b0bea06941da8a0510f219e49078da1057d06960d28a2084ff0c740029057050e41ea117c31d06821e8c002831f1bce01c2045c75d011506e62e986c125f624b20d2cf312ae64a720bdc0f326ad0466033844d2449042e2f6862880bb4a348374005863a001402e87a320f1017618e8005251a41bc7cc892d063a0014171831f010a042c189905b047a1a541ef90490bea4a3483783f90ba621e443f882911ca19241a44005863a0a4c9468f9b05260c7c18e80850626001434a8f94800b) (ReplayFast.packedGroup 6 0xde27d8001806e023400084f11b5d000601b816f1b2600046df85791112229c4838d651b4505be27e808d806e369c00080371b7e36d424b853f011a00fcab0408d8002176401b8dbf1b6a125c101955880b711d44468e80806f000401b85d3011a00ec24d9557246221fc46483f71da2000401b805b011a00ec2e9849b24620a4443f88c907ee21e4442816f022e3abc707848d084a361c719820b81e652520b7c03b0ba6126c918887f11920fdc12f8ec2811b10c42788431063a00dc02d808d08a20a44703408d886200dc02d80010af215ec2bb86e708a213bc105816f011a347c24e8ed11c1e1644ab2408d82e2155c228808d2ab622ac4638462811b14942918eab084a38bc120808d1daa17842ff82ff0e8218943448552811b15f42bd85f328ce10b46c0805101e602320b7c51f05ea016c2288037000215f42bc81e103d607b42bd84351a2634ec67b849d0c9a34e47688e0f004e14bc2c88acb02de2cea21ac4510dce15ec2ab84c3098a10d422d8ac1159e1934566445b8af61614690875908b516160578bab0c9a2ea221ad1fd044e44ba105c57d0af215ec2bb84350416350469a84c30ca2350a21ac6e70a3e10d2277c451110e2324231c3f708b70a447074435a83611442bc85771a4632bc24e85231a8e14945a08eaf086a221c45682912ab6382221ac36303c207ac3bf857b084a1f9ca12946727e910c6000803708623a44aad88ab118e0fdc74a4431863a3a3401b80010af63a543ac849d051639142138f3105ea13b4690431d800200dc24a857d28f622444649559063a3a52213c5790af615dcab68d1e863b12542be947b11222324aac88ad2ab60c72212c57d0af610c21d0c09b0afa15e42134037884a3a7c27e8de9006e3b840de83a0884f124c4018426874313f46f48001251a13c470c8ed906165574aad41178a2a12cc21a8923022e165c1d044258002109476c955b115a21fcab58ee0884b3b8400085790aee55ac24c887f119215bc0de84f51bd10fde24e955880b7016c22b8e9f03330a4c739405b80b6113c21e800100760fdc0cc8eb687ef00ec24d858510f221fc44288c9084a5564757405b889e116c01d843d00020fdc43c888500b6126c7748eb708c612346c7405b8af615dc27784c1097e12f402d84ed1a3d13be2be85790af63454689445b887a000401d92cd1db2161443c888508b6113c755445b887a10942468ed508c63602213c5790aee124c9e8431d89e23b4212fc48f2b6e55520ccc43f1aed035e919842480030004778405b8f1215e40f081ed0efe15dc6918ad10dc23512000c00100b63b346e194770516395202dc05b01ae3a8c2ea871b1b85035e000831d2426387202dc001063a387421e805b1dda0c7470e80d71b2211142c440d7887a000418e81991c39000618e8e1d1d76000406b8eed087e110c751845b1b21035e6e18ebb000210f418e8e1d01ae364422084511d45035e75d8001087a0c7470e857d0af601147c780f3244a3a8ca4a80511c7617dc216888501ad000618e8e1d0b1a3644213888510f200047c78ea31b86097601d858480030c7470e858d1b22109c44288e709de38ec2fb8eed0b960004445825d04be187414e8679045d13be18e8e1d0b1a3644022806508c24892000c31d1c3a16346c88427110a21e4000805109de3a8c2c28dc2884f01142be857b084e10940288eed08c648922c6cdc30afa15ec02c8427110a21e418e8e1d005e16142c4d28d1d4516162ea9454891b15f42bd80590882109a23ac48d08e90c761478e84853f1a3c14f416f81020c749bf816e8b07508c99b812e8b031c1c30d87148aff086ca9a423d8eee08f20bac081042a234c46a88130ffa05d40f4831c8aa319749b0451b8766323a28cc64f26251406a4980590ea913de0888fa889074eb430586b0890343bc0de903e8327064c1c944738792047c02e42bd982e547462c4071857a01c222ec2bd0d85113615e858888970af481d4447857a15fa015c2bd005510ce15e877488570af43154115857a0452126c2bd049908a615e8228830b0af40c241a9857a06a220ac2bd136d0b7e15e82de881b0af450b4403857a362a1fdc2bd0c790fe615e848087db0af451a43dd857a1a821edc2bd13a90f5e15e8a1c87ab0af4508406d857a01b21e6c2bd12fd0e8615e87a083170af40c54395857a264a1c7c2bd131d018e15e806286ab0af42d44349857a2492196c2bd0f51053615a8e5681a705346788ccb1956034c5924055984619bc6148c25184e0d241aa8a9b043a0e3c112805517f20cb493e88d311aa216447a899b0a023624a1483d50f0e1e0c5ea8c1d14ea137c06d86b30e0e2fa44c3814102760cdc16280c8871f0d5454d8c251852308c64b84b086ff0b14359811b01910d56611806f15f208641a48c25185219bc2c988d511ea0acc1ea43499812308c1a4893b25b90d26614832d8aca306a02acc29065a30241d78054865b30a4612832d1a562efa196cc2318521cc46128d990c9a15941598a9b07724e02194ce51000a0fd218fc0ad171d0c7610a93828133086c32e80bf013216ea178c2ef080e0c2482e8f0f088a4182177c2ef05e20212189cd0718110b5e15e87d885ab0dac9ef427f8b46329208cc4b305ad011e023811884f70af4037818905a908f6a4487028403001412b40c9865a)) (q (ReplayFast.packedGroup 6 0x112422884fb09fa011c9a6846523ee087c04490451e6643fc85286930472015c0d280ff07fe026c46180f68113112427e8451007a13ec01c804708ca13c410f91f701121b9c092853d016a2d6c34b8c2e816b06f4146907a8113112427e803d08a213ec24986e70249011e22484fd007213c401e845109f6011c10f84fb0892114401e84f1007213f414f8505008e048c8fb85250a3e022437381250136124c29e8165010a040407f81bd0d2e06cc6768b330fe6020405a41658a7a124c04d869309ca22ac4478477094a05c2092c20323cd022678e8f8d061603fc34980890249048e8fb896b1f7a43ec8228f3321fe06f407f869309d222c445488ab101a1fd4474888f118e0494091816902ca069637390ea82cb026c249853d1c2e02d423b85710ade167c04086b72b121862080d031010a06f45ad84930dce479a01cc4f1007a112422884fb205243dc8f891eb0d2613f414f909723de0c2c07f80390a0a13a445888352a1e1bb47c28341230100e607f83ff08a243dc01c8237269a11948898f8500ae270c41688a705961f4c4449139013614ec79891e2807b011c01e40d781521d14798403d88c611d4224845109fa47dc14f84f109f61b9c24784a501ae00f4080808501fe06f45ad869702ca026c29e81b3149233b414887f3034a3cd403c80b482cb0a4487641018836174c0808291207a357c865403d88a2106c4e6803d1f6a04047df403d88a200f4042901f1e1640bca748895106a543c182872c807b273420d8101007a11fa080c7590d2618d429e94e9112200b447288ad119223c42a084eb09ca15b42b886550dd2040410980fa81af0ffc8fb841b08f2273478290271f4240ac6d98fb92032558c26880ff06161a4c11b8635105a20d43a9874f28ca209c45381650bde17c427485111172035a23cc3ff052225ac87a90411e5e43e487480ff0d2618d404d947b112222b42748505269a428c11c93e688c713c4224845108c6408414890ee88c7112422884f1091a118c373829121cd118e22484fb09e213f423a8451053e118c246809b0c6a252c8fb829121e612043ac848f094a11e444a8891005a1fd446488f1016a15cc06f858709b619e432a448f889219f40b8448d88a23edc1478ff888eb13c423a848d092212743739016891b408424a86e723b911d627d844908a213f423a8491093a11fc246803d0dce3ed2246c6e7203d11fe3738f9e88eb13ec224845109fa11d424a82910dce43a223acf051f4240ac7dc865309a11196a3785ad28e9118e87882912045116e747839c886b29041c6436186c236c2218cb09160a193457d442d83ae124c5ad4427a0d6109c7cb4425884a11c2213c29320cd109614e822e808300ec01a80411ded0e761ce8b5a881f2c241b58c18881b5484a8f83572b1e20521fbc7c124b10fb615a8644813f051c10a8081013d0e86106836921710e4e27b90a50526428218ec9f113150c5e20d877685ff0bfc035950c85ff1b4c96142fb84364f120a8c15122d90bd62b28c4e85d314d428342db89761ddc30242d384c60b4a151c72713e21bd43a342958be63dd213bc68b0659097e7848ef7051e3bf2120c32d0e8210320fdc4fb23e100f601e81fa843f3ef47d2903123ee07ec8124203a1d642440fdc9c31066202c41688a70616390c44485631f8d07b6265806a83d7009c11741e7862e10ac16d41e1919a14e20d5caeb15ba0d9c56d410d821a49720ccc2a704ed05be14e821f0ed104de1548ebc80030004495412780021f9208bc0010f15035e00088e0811b01b4136405b93e20fb201bc86703ca3272005c11510a5002638e8416800300dc0b7803b0af215dc0fd8499001200040de856f118a2324453887f09ce24b4207843d00b63adc08b8ed8800304dc02d808d02de00043598dd50966113c9aa82031b8e37a46b384d91bc6147c0d54009806e05bc24c808d0002035c0048de31bd224b40cc8878801300dc0b7849900761e243c2857d0af2079c0f081eb03da15ec2bb81bd0ade231446588c9244e221440687f510fe1234212892d0fd633f4207859b0b3210b4004800b016a049c09180eb0ff61fdc3fc881324c6217c42193fb05460ba417d839304ea0a52101c461026e016c259851f296507ee0468ddf02de00dc00084f31da2139c456887f125a3b820ccc885091a10946b384651b8d035e0b785cf006e00ec21f80d70821016e17a808d006e000402d84f30481016e046803702de00ec02d8198826f15e42bb81370406340c0b780371a46126412f81fa840715e42bb82ff026e2eb42be8d3d006e13041018d2284bf15e42bb857d026e34f4259816f087a15e42bb857b1a823abc2208d870a4a4c3a0fdc5790aee04dc17a8d22826f0bfc2bb8137063a07ec12f8b9a863b009c2bb825f158507ee0568036826f15f42bb825f1a2e15dc12f8d2905fe2e6c09b8427293249d418e41378aee097c17f8b9b08fe12cc18e94230af615dc68f8a4d0002109c36d87e303f604da18ec08d006e37a40de8ee085ff02340eb42f582de00dc24784991d85097e0b780370936126477042418af215dc7618dd927fa3afa101c0af15a105be00084fb02dd06666f48ec907423b820b7ce9f033200da046c4ff000100de000803709fe364a01bc001006e21e445384e709e636ba01bc0371b4e00fc6da8e991b7d) (q (ReplayFast.packedGroup 6 0x9261248ffa87f7178c026928d09a50d1e01286ca84f709ec28342d587f60d1a091c6d10245066605081988453085c16a41fd83fa08a20c2c1fd03090bce08d82f2867707f42a5424d83fa0932114c1f1045106160f88184866f14bc03784da866b1174064420f80de0e2a039c0ad158a193c564406b816202cc5484035a05a1abc1f3403387a214bc0198b0915ae00d42ee8afa806b398c57d403382c6024c01a806b098601cc0ab820f0a3e3c14019875f1df9083e0ab8163024a02043298aaa80e7130c0b180931e120494533851f205215ac0198c2880d7024c6de84491e1100d604986790c5a36f4784902d024a0ed42ee84b080672aac621809f1899000619a8b0700e600d43168c5d186a0cdc5b380b3184e000462c80330a0e01ac5548a6508c63c1a01ac33716ce009c554820f186a02cc0008c5900660ad45e593910fee226c93184c3188233149d1946900690cde0398c27000231642978b07066e31740138aa90a3e130c625809f18810cde0008c590a5e01cc019930f066e01ac554433780023164122867900e618b461a8c610ca614bc5838c270066118c0408f88866b00042978c58806700cc039c0010a563162019c0730066000462c8073048a2d9c3e18c17077e0eb45f18c050e7e530a039cc1718c20f1403942bf9ae64cf2019cc35182e00cc62e800118b209145b3934110e61ffc2978b07184e0afc5548a6512350afe60b803318ba000462c824516ce4d044398869103e14bc72484c50a3e3104625865d263e10742a881e5095a124498e4073984e305c0198c5d0f76000462c8c610a5e2c1c10b8b2310e223d461a864d267a1a0432e8073188213145544033800231640198b67048a31842978b07186a305c0138aa9043602c45ba88730ffe132453280e6806700cc60b403598a6119c9a28c048067009c61a8aa9015a000462c852f160e13240498a651dc6039c782877d0fee130c44d8f091882124499440018066161c0008a6918c22d9c01a8c5d004e2aa4150c68727ee079445f88d0806b0004630803307fe2d9a000c03316ce00042b38c34800300d40008c5d00662d9c1508aa9265620441e48c1717c60af636e946a8543000462e803316ce0a8446d88a4854321d45d18019182d00d6602800118ba00cc5b38643186900060198b67186a159c4088c170002314c01a83c917c603e639e885a806b009c5548c3500662d9c2b380ad042603e40198b6703ca0cd2000c027155230d40198b670ace204460b80ad032a00045b780bd08b100060198b67032a009c5548c350ace204460b80ad04260f241db8be3180a212426f8b0717e605140008458806700d462e84750066305c23c82a0806b00cc33c82c30066305c01a82a198c20f1496e8565186900d603780330b0e0af2019c0190066318461a82a118ba194411289d315524ee410e80b108ee314c989927d0e6a358c3c1865b0cb2233c46888d5117a225c3fe84a30942567c22292990b9e00d423781e50176239c0078544806730d41508c5d13ae274c3d7865308fe0f2c1dc8be3180a137c5f9803306f600141ab8b070432051431184650f0e1e0c32d86590cbe234c46a8a8f1796216447a86b305660cdc340894b15521a540ba93e4806711fc1dc8c0507962f8c26f8bf3034230d42b286530f5e0a8462e822507ea1e348fd9405058a00cc03782b3160e24545e5403384e2317455482bf016248249768d632b2e0a9c46988d10f0e25bc42c8843112e050414b84a306761114019447f986a15941508c5d00324cfc5544479ab1e305c2c38479058626a42108c0488f3563c03782bd881a0af223bc5670ab22d9c62984f9182e547c4a68be288eb161c1ab82bd0543009c5548c35043a089415a8bcb016202f49c887f70ffa498c46a846518c24ee462985590b1e1df4150827104e64ecc60244658f5e4c0222cc2b5179501ce039846312e901ce30b807318b2114c22c8d6888c7114c040861725120d5c23187fb102604b425c446381ce11660588d9888a72c14583861715f111265828aa701023092216d55317a90ffe1e782130ad2193c28c8783252901e603c80bb26710d9e3e78454860b4f5435d42f59ec60a2c79d42e98dea1b645d742d7813e30b212fc4fb09fa4a3412f42cb986230dc023856911be2d6a160c0f705d213ec4f8852d08a213f401c876d05fa0cbc0eb8169190e2d6c065861500f60a443f4428d82ce3f1212fc2fd065e2f5a060c25f01820a441468f62853f39a46cb8b1306ce2d22020caeb06ca2e12017c041172a3ca40178fb0851f19b4334866b17b24dba0bac175286908e630b803c843f19343d686b70472377433f8781043d08e635b87870f062174385421fa5061d8a066cbd5019a397402e420380de15520d9c49d16b506966fd81a51bfa43ea0d2c28f0ecd05962fe816482d3075c9658b5a82cb114c720408b9cd62c946788cf3199633ac04581470dd2043c43786b3116a4cc4281412598360b0457d41238f7e4b9a080c7210e2e090207bc45925861a3c22c85e112be0a7c20c801509c6356411782d701ee03fe24385490e8a24d207bc52d2b8102d65f1811f1659026e9148920811330d457d80a51815011e2dc8c2f05ea315201ec6ab23dd002e171800b05f900e627e84f1007a00e40239025212606f4373842d23bd011e01c84f1007a) (ReplayFast.packedGroup 6 0xe8c2ce8c1317be086c058829b270e16d418581e90c762c0a04fc04b058614b4000852f0132012c264851f098603940538e1f19fe14bc05f93ab15ee027c60740e5953630242df8c1c814f130c28f852d00021eac29780a714fa2a6454f8aa1042e3c3420e88bb04b221d43ae83e8814f130c29780a715ee16fc57e40a78986147c29680010f56085404080a7181a30e44a0875d1d25029e28f852d0002475c0528c0e8133012c0198aab014e14bc2968b090002039460c840f0132317c264851f098630a462691d71885026629680010a5e2c240528099185212f462140e58a5a00042978b09155614ac28f8c29189a0d9c1ab812d23ae205c621891d09860642053c04b0066011c2d98aab18b6306495c8c5f0b6a029c5848c1906ae0dac3478365146e00041748be4814f0874a2b404b8066012c02381a3014e316c0378b090432009c62f80e51b7a38141598bcc81cb070c30740a78096011c0198565014e068c00c81c2814f009c0728c2300de2c0c62b94230346029c00080191826085c99e8b7510aa1e1c3c1886f10e230f41d18813116a23d422586b30d0205043068523188e1444287844309ba4d4c2a9835713e1029e01380e51846315c3d6806f1606508c0d182230e02185c05380190399039600c802718ae01bc58194230346304c0e1821709821012053c1a3000208a4437886d116a23cc072943d14c21d8c4a1941117bd012e0f6806f004e132c29680010096317c5848c19076a029a025c0330a5a000426581ed00de009c0d8855f0096114c189836b037e147c0d181c3045221bc40988b5122e074c4cd8c1f184a29cc0a386e9128250bc90885a700623f1c457888883a708a443788b50c2e31244a084431db906fe1448c20809714b400081ed00de009c0258c511602029c608404b8a5a000426581ed00de009c28f81a3038607340df8aff08622be4374804b102a04ecabb404b8736012a0dfc7ab04520dac0df886f10e2312448b88f50c9a50aa0e6c1c3004e088c0378c152822000440a821f17a5070e11181d302760ef20dfc4a9006b046cabb4033806a2b54019802700de07b426581bf0ad62d9456b8b5716b214b46a780a7000106fe01a8ad50066132c0f6806f004e2da462f8b0918321eec10681db0a5a0004374840f076a392c0df8d84806700d456a852d0a5600ca0c8c72b18bd00d60e1820303ba00d43a5819105862a943e094ef18261cf44e4812303fe1b2c91b80011cee0cb435986e305f5070e0ee8203006a1d2c0e187c50e7a13cc3b841c381f22f7c21d943d18020ecc3a281cd27aa51e20c8c73d00de2c0c12d80f917be047c1e48191119a2c0c2768c47028e000407288bb10320e820c8c02718ae1944059806f1606083439e943d0aa630040c881c3103a21146e2827305662f1a12dc06f160608340138c57182653bc9a080b30ca22154437887310da30f445a8859103e22644218dc504e20b1c0c881ad0386300408d811f04e62f7c5e386dd08f6388412d82f700020394a4c850308ce102424f42f78e7a1efc291898b188e1d94a198bee858f009c62b934110de22d40378b030fc613742768c47028e143c3c3936081cb1374276942f188d00d607281ed098a009c101852b06b2147c29680010c5a02cc01a82a3804e012c3f68c14806b185c01a42898c2e3142072c2030a56158434d80e484df02fc43340e5954602bc5518c210a5e2c04040809301ca130c628826f182214b423189651e0d09be2978b01014a0926296800081cb2a8c610852f160230ec072851f1889080e0ee8b630a5e2b5c13780010a562d6410180270a3e09245b284b1098a2d7c3d9871316b9080e2958b590a5e2b5c5448a670512147c5af820306ae4a22101c2150002080c7c58b6509862d72144c0010a562d64544852f15ae02945ab426f83ba14b45b142038f6619e410a80811a9e215a0eec567135a1cf40ee820315ad09261ab836b29b62d5a101c21914e22d9476b88d3122e233400086bb0d661b745a8836924221e1c9d241dd935a1cf4538856703ba14cc5ac41dd8ace2d940378a890a6a00046a78e290d75076e28f8c4c829329540ed934a80070d2439f89890cd2000a06cc56b03ba0f1c9e440ab8dbe3c1406c8f8480f3086c74e886f122e216445a951d0f6e14bc03c82030b82184417689cb029202ac22193670a4a311a055c6eb04363a7443987ff10de216429488a301ce07a405c80ab08520ce2101d51d17dd0526163814912e107ce05b81e524020ac2086c2ef05ee017207ec0fd0dba03f4002928d023a318c306850d06a20004383809081fb03f4002928d023a0ad413784df0c1a0534519840b0f9a318c1fa9289040607cc08682a304921a2c1a883e1097e482c009801524ba16dc14443e1800a4a3408e80fd0f9a0ad41fa81f3021a1834151835104de318c205814d1466137c944820304921a2c2d7863f003a12fc144c48507c20a2478443e1a51a11740e482b886a318344e78000849348a41f08248821b09bc002946d0636004c1a88797021903f6002928d023a318c1718475063649cc237847700ba3fd407e8fda88ef0d84ada89ea88eb4a3400282bb023a19b4631845908ba11be7848efd05130a2477c445d8e0e183408e867900021f1c4f8898b195228cc31088ed1102249c8058fd105123fd222cc0912001))))) (q (q (q (ReplayFast.packedGroup 6 0x5e435d899a827f13fc27d81be81a701bc079851f099614b496181ed098a009c04b8451135622dc28181790236034a038c0f3053a132c0f684c500de037c17f82ad0ce619c4154807109f604fc3cc87910bce482c0b7801307ad04fe35c82cf094e372c09f416f88a206dc2f39273241608fc00a81f926de06fa038c52d01e605bc01c84fd0996114415482ff03da01bc038814f04071cbca7e416f81e60aa426582ff03da1314037816f0a0628242968071029e07e6a67834d29f901c626581ed01e601bc038416f8a5a01bc0f684cb01e60bfc0b782a9098a053ca6794fd06060d320b7c7990f3e487c1c685eb064205ba0eec067008e08e4000407180e20e320edc33d07de0fc413441d9842e0afa0e9d0e921ee12547dc41cd9f86441c24d9104838b06ac4b241c18b7a0bbc203830920b906f62168307024906ae392858b25120c02020c94703560da402041b9808e53ea0cec0050719045e9d6834880b30dbc19a405580aa4d4c02c811682ff159490441758f5e1594acd41178f620f4c8e88edd021e1ba42e68d9b0be61ad447388e9110a20a410488ff0cc2045a0b5cfaf051a3ff2042c37d010904f629c80391c55048638384431e15037606e89d114d5028605080a90975031e0bf837b018e48541ba8381056a1f3411583a70a4a0482063c53300de4d5c063409181221162098d119050e3f82063c52f027a0dd41c0837b0262094c29285ad0a66004c21c82b5002e1f3412985b10b5a1bfc1fd82530b620b742d793d3036e4a3403788770d52031c19d8a07073e12aa09ec37b060a04c615a8375045614943e6838102fe0e9c090c3950d460702048c0911ac102661f78114810b019c11282b5086608941d3852304a64a3472893d50b620672033c08518ae019c553809918be070c04c8c5f010a315c0908c151b3e0712090c067154e04c40428c570132317c3d781b9160a05d461281210002148409e8c48826306f4033813116ca05ac09d81210002026462f808518ae2a9c1b18bf109be300c1dc805d02da05420b5c067154e02c4619413196ca0484000808518ae026462f87af00ce2a9c5f081cd02d60da45828131286a23446e785b511e6330c628855b0fad05ae04c8c5f17c2048400086b7010a315c3d78067154e08740e98b0502ea30943d3816a83a70484000809918be2f8435b8067154e021462b821d0a4a1e9c62441cd8132317c5f083cb010a315c60a81c5920a30ca090c0850241070e2b482a08133021404c81218a62048204cc099037b2c140dcc533010a048204cc08500ce136c04c816b8a42312204cc09928fa019c553808518ae000410e87a70d661aea090c06709b50266171808500ce00043a6809909b6019c553808518ae45b446988b5043a10f42908c490f4e06044608edd0b9a52c44758d9a8133019c553808518ae00048b688d124be30cc0238163043a10346938b6501f202bc6288151032a05b40e24085810a011c619408580ce14bc042852b089102162978067013204840338aa7010a14bc5b2852d0a3e2c1412280011892085462f87ab25123d7c1ab8e930eb63e12090c067058502160d88067154e06e4297852b1866141c22480471e09019e03380191829019e1f180850a5a132c033408598ae0214a789336810b30cc0238245010a36f48d54085848a317c1f183af0386068460140678002309428f82a280ab085c4d38e9c807f3fcc149916a8053141c230802921fe0114912806723b61a9c8f9806f010a00fc94682c3239a212421f85350a5e0152042c029248243fa01fc67908c200a487f820b222a1a9c8f98183010a01bc022922500ce476c09091f5087e00fca22903101622a6a090c029018643fa014c16b08c20484014416b848e118421b91cd2062141c0b18183031a02148c382f902d6545441991ed1102073435391f3087e476c28a94b3096606f20e6c79d239906f669291e6824314240428065222a019c8ed90310a0e058c0c6918705f207640fd8f8f037a073409081d283b3461c17c8085048e10dc8e6816b2a2a20b48f6920f284e0cc41998407065e07620e9c4f123d907362eb94c6837f075c22d419180de009c5908b83023e320a045c08b16b50506357902c825b15ac44f40e58abe455a053c6dd161d0266295809280f3009c29593a68097095c92081f90239011e0198245009600cc04c855f00f2011ca0e80e50a5e14ac28f852d000255dc3d58aa316022f746108c4506d2029a072c51f0a5614b409d80010f5614bc2d9928915462c045ee8c21188a0d5c053c2150d6e02047494047806601e42d98046813f0da40004079813215940258033013e011c5528c130586029c03c80e50b6a0f14581814118261ec40964141828e148c623412d982614c46118b0301023992072c6d90f8e0d5c2da87650d1e27f203cc033013e011c04c856500f216d45e740798132159404f812d1846000401980a70276011c0d18c1300962a9407280b70282088409992ff00f1050661180011826029458140e581ca304a096c04b0132159404f82c318262a9425f85bf187903969d58aa4814f00cc02580990aca027c0238c130f622a9410d8bdf0b3a029c3c0872911be244c26e80e50d8a0002072cc4718262a9429a952b160621bc0a39296814f027c04c85650b3a00cc025804718261ec4552821b0ca6) (ReplayFast.packedGroup 6 0x14dc0328027095e490403080c90b8a07f413d40f3927e07f41924065804e03cc03282a512a6525a079c20b074d0356292934c811f024c0c480f300f205c43358093004e0094047817d020603fc06a4103897625bc0a788071e6103ce07980ff808a025a079c0272a5103c629a8093804e024a06fc0af278d031606280d380322ae2062c56303621d3418f899b205101d655e8aaf04862a3201bd3b50067009c54d80c5006601d40698c23006e0542069c0c51a1200cc013807518122a6c38788d50ffa039c01bc0b1183500ce60d8c0929fa53fc0a983570de22d64062835f004e2a6c0198036818b14bca7e40a9818a474c22291b88107011c1654071817a02fc634406f8ba21dba036ca8714e9010690f85028033020c35d80830da202a403880411bc2010400c80d300da169445b40418152020c00c80d300e201bc206896d145601042a183c3008102a60388019182601bc00c8af7003202a406980df16d6009c641821900da01c40798c7b0ca2203c2b380b30cba03b48058f0918fa11142608e3881bf009c00c80d30152320c10c808300da01bc2068c7b116e037c4978c7f1e62119c2ac857527664f3419f40df8032034c09185a481a30a4c09840a98106548405480830032034c037802701a20a7c6728e3111a6234440988b524be037c66e80f11d722e0c71380b319a903c600c80270446177c0d180f109ba25bca17815f19b5037e00c802701a233940388cdf00de034c14f80a900da037c66d8949129e0604359811b0205037e0388019004e339466f80df01e2088c03780d3053e057c4c38cd5071a050a06fc01901a6009c75c8b83032225da068c2191dae234492f80830032034c038806f01a225e400c80d300de0e3406f40d1881a1e6c0bb80408153086400c80d300de009c0548387162a03fc06880df9dae235447a806d01e6037c32895a11eaa45c43408dcb1d1e0734175814e81ff33942d18ca681a309fc66b40a9aa42020e04180a90032034c0378488815302a403880190106133a054c0d30032075c07f808300da01c407980d122d21e8c0548a4f14d903fe07f8083003239e207fc0830032034c0388c7b2a3a324a041c06d010622dc069812f17ca034c00c807100de04fc1e280fe827f04bc069801917a504be0978083027d04be037812f02aa0d94584415580323062097c01901a601c4037868d025e0d941e58019004e159410c935b0f06146460a412f8796194c00c807100de009c0978b1f164205543c18a7682ab2c7c2b28653277d04be1e5801901a601c403780ff920a1a32041c02700e2020ca11801901a601c403780270b3a304c5818c5b008e07640334083930203fc041806d00e203cc49781d70a621c9429184f5243e05c408c84a501ae06ba07fc027003204bc06989bf1ffe02cc07f8b868107034c041414380da3a3c94e814e827f01b445b40f58e0e0002069d51f01a503b6328814281a7009c03380ed01a6006403886c900de401401394231862304c62d86c7057d03b600c815501a601c40378027200a03fc1ff83cf27ee15a409f88d1102232d442180f519aa357407681d119b903fe5ab83c501fe4b720aac0d3003227ac5b48c190a8630da09fc65727ee234492f85691dde0a2c6f740ff8aca2d6a07ac027025d034e013801901a636f400c80d300e201bc01380672a4219444bc40d381a61aec36e80d381fe034c1ab807100de009c033836115162ee417680470cee304c0ec8b0281a703d403780d3081a009c6de40ff844604fa07ac0f502aa086403780d3081a088c09f80fe82ab03d403780d3081a088c09f801900e2009c03383611826316c10b82bf008e30c207fc01900e2009c0338361282a4cdc307878314ee302a07ac0f500de034c206822301fe04fe0d0941081ff00640378d57003201bc70540f580e201bc58140d3829e088c036807101e6009c069801901e207ac15482a508be019c0aa8d592a3e067c545896f0c9e059452940d380da01c4079802701be019c00c822f08020a74a79864f2a3e2a2a068c071004e160a054c53101ea0064038806f0f3613fc35d85a5253e107c4118cd9266e34b2046c2470181020e00c85a480db115c069801900e201bc036813d041d01b6069806d01a613ec27e803908a203dc038817101a21294037801901e60e0c8fb835700e2037c09f86a502aa072c07a842a80db0dcc0698039003201c40b8806f004e03d415d950d0eee09341ea840306aa01b435e80a901fd01b6036808d0b5a10642918082827f1cbc4dc82cf0a021ae2069c071027e01bc07b84fb0a7227c40f082c108a203cc27e91f702e212942788039004e037c0238dbd03f6425c8f78f8501a60b948f5413f81ee11440f582b300e201bc0138523027a248428e8e5a81a745fc8ba897d0a023d42067c6170001022e9b8825125c101c60f682bb011601c403781ed0a5a0e3400284cb2586131401383a7034a1f546cc81dd06b1022e03781ed0a5a01c4a0e838c80e308c407980cf099614b4961807103da131403780270b2a147c06984f509e20f346d6813f012e22dc4d58179011504fe490835303f1034e07984cb0a5a4b0c0f684c500de009c06994cf1a4e2484a7e865106a627a422882030faa0772069c0f3099614b4961829d03da131401380df029e1f54200813f01a60d4c04b845129e6)) (q (ReplayFast.packedGroup 6 0x509c7a2833112a1022ea3d8f5c80f30064347841703560b0a02fc33300be098203bc0ab02d101d607e902d138e3ff2038c6bb00e20ad403a86dd009501d615a8347275a0d244c485c280e31aec15a83ef0dba06dc1d380710f82045c97b8279022a39c2038c667026e0abc0f38e7080ab0e2406383848007000c2618c1d00aa000c9448357003214bc0388afb024a2ac410a92450ff6204c9a9851f19d501c6001852f15f2006454d805500064a241bb8357056a130c1988071042a26d44d88001177e01d403b807d01161fdc44d9371274611ac03c408b8162034a03cc3d924c622cc9708251284e2374a17883b024e04143f04075842a03ac3fd87f71026498c44d93530115000e001807506ae14d429b80328007000c604807506ae102c03c809380322a6c5ac81c3184501e603a83571852547c6d586f50d1e52ea03ac003181201d403c80c7008901e603c8075273a14e415a87cd0916089434580930a2a1bec2e481d4812726bc0eb407580ea015403cc377029e1f3415a868b13160a041cc818680eb308c5ac8019153601d4056821300aa01e4596916d11aa1ff49c882b5161501e60008e3111aa1ff49c882b5177d01d602a8061818e14da02acc090007018461183e300320154061819b00f20d5c2618075000602d404987fd10e20f9474e81f506e60002049c0df16b1000e03a84c307c6006402a80c3033601e41ab80930dea0dcc5ac800307ca21cc3ff80d501be049206ac91b01e5000e00180ee812701e406183e32a3e0e3203ac3e300320154061819b00f22a34558807501262aec3db869b03c62ad2049ca8106ae0f8c37a8373155a0efc1f28873103e1a2c21a89890e7a2abc55a85610a3501d65588a81151a1f2c1988abd14aa15ac4398093103e2ad403a86f506e62ab428d8aaf0d16492a03acab5151a2af452a886f116a2a041f1838d15760b8c28f8ab3285e1374083943d00e9030e297807906e20de402a835700c2006455b8b8d1a12322c17083bf10e6030c685812d19dd030e0308055171a01e41bc837119160efc684835705c221cc1fb8d0300322adc6778761113d015602a852f00c201e467783791a120d5c00c8ab704363a7443987ff059a0154297806100f20dc464580c319de0364685842119720ea43e0866b06f234241ab8019156e086c74e886b10be088405b80bd026631ac0d18d030e6e07cc1a2834901aa0cea06cc52f06f234241ab8019156e086c74e886d11e60dc464583c10d6e03942da8d0281871be402ac061184601e41ab84c3048a02bc05a8c29275602bc03c8357098609142968001185219e405f8b27145e28c402a80c2816b00640928ce914be33d2057c019153501e6030801901c601e40228c23153600643db83e30e0200cc0579339024a1edc1f18701006602c42bf40af898602fc60e407987c6038c38080330f6e02d4030801901e24d9403c82c504363a74435885f01fe2e34057826f19f502be10d866b19de02bc2bf81e501b2342c3e08989065a32e439483ad032503fe26186f881e3018461180e307c61c04019801903363a7443987ff098603c40928ab101e7491467440f190e61ffc00c8b591536037e06f8c1c81c70004030852d184501e655b8079045a2ac427e88b6816b018405a84c3184501160a98044816b1be400c80b50dea0f8c01986fd000230a437180f115022acc071810e81e3086c75380e38d66107a05ac3e30dea00cc3cb86e3048a066c96281ff0d6613fc7538427016a2e42030d51d00c20f8ca90803280c3018407181532a3a0d5c022c0450de1038e1f180e307c61f1c37a951d06ae25843478d7c80c3161c1f1806081c700cca8e40d380e203a2062c0b102e9030e28f8cf6814f00641614035806a00de00c84da806b33c429680a7199e4e3c01a8d05006e078c5c740378a5a34340538ccf0a5e2cac01b82451a1e28ec51e80550a3e340202ac2171d3a21bc48b88b5102621d402a40a7806a341405381ed157209146878cf11336157c0589028814f00d46828b8f018a343c6f88cf11976158405983b71ff5024e1088e4f02920f1c24a9388806b034c2968093199e034c01a8d0f048a2e3c39e80f11656147c6808d0d0a16029c6464093806a038c687403581e2034c28f8d01012614b401a85b3199d00d65958d0d0f56051c1b580350369024e0788b2b0186024c66740f18a5e034a061c0c301a71c4406940e38e7a4a1a061c74d03da2ae418f8cf113361e948144093971e085c3d8874d07c6180c591887300322ae40968cf0811f14c44fb40659f5e13f486890cd03ae1e540d9406380c6459c6fd800500ca394402e4065823601747fe91af00ca46a2031d1af2352018c02e8ffd00cb0ec40eb81b280c737ec7fe91af09fa464427a91a5125a21e4426927323623ff48d78a5105164524894814b07be4432030cc231812291c4f092dc808b118402140278126060c0c4820b008a009c0719241244a018c03080650a6e023a032c02700ca14dc2e2406583fa0322021c065012601e401385370086056c969808f074e062406181850bb60f6a061c3a702a6397c0cc929d047a05c2047c4af0186490400e80610b5e397c13e85c4808703c407f8045074e024c29b82bb054e010c04780f307b503fe049818301e203fc1d380930a6e023c079827a81ff024c0c180e30126) (ReplayFast.packedGroup 6 0x1a3c15a804d00060f7c02580e3029d000e022804d0052000c01282b500e200ec2998097050a2bcc26f82b8809b102c012c025008b14c400140258052000c0128533299d00960148c0b2a3a00a401d8c3080071a3c0178159005204bc01d817104ce01840018025028255a40478053191100963bb82ba800700bc0ac8029007605c408280df0006009425d4003809a00bc0ac8029025e00ec0b8826701be0114001806104be1a3cab485350656038c644404d82b200a4097802f04be00ec0b8810504ce000c0269569029d013616d81788077056401484c32512132401d81410a5e037a01dc52f15f6306ca67852718560b5c0694029805e00a40a9803b230100ce017845700721ddc0b84029805e24bc22b802f125e03dc017803d08a200bc02381d30052011c27d84511296056427e91f7007219e417c88fd105e23a401984b523a900ce01c84fb02b2114427e91f71296011c17c829102b200cc2f9900e806723f441788e90cf204dc037861d02424052014c159005e19e42a780f71d1201342288033008e13ec27e91f7012604dc0144093805e05642a7803901ee03ba026c02f02b2115c2a7403382aa3cca017c09b074e00cc3e3804d251a056408e802f051e27ec04a93d5063900be9468033009a04741478075005e005400e946d028500be017804d00664a3408e828f00ea0aec266809b10ee053c049920b05a616bc24284bf25d20c3c0714093809a00cc946811d051e01d404d814f0092075c07140758bfe48742f18015020100ce026809b005e00cc0a7868f02b2014e1d3807501c604a4a6780b101b100ce04d804d029e00bc1d3928d04a6490404a92150a8e16bc00a84cd090a21dc25f8032809b026c1d3802f01364a340298005009a094c90a85af002a121425f84b3096e21dc00189fb01fd00be04d87cd0d161a3c01783ef074e0ca49468053000a06dc12992150b5e00542438485097e12cc43b8125290e0f52017c68f00e21f3404d9289016a05640a6802f08aa024a017c14d0d7219e422b844f005e129c4dc89e3008e0a0a0acc461008502d615a928d016a118415a87cd0096115404d814f0d1e038e0728074816b010c03084688137191415a809b0faa12fc94e8f310e9206b425b84c328ee0bac09880b503161c64914838a816b010c2a3812f016a06e204dc1590faa12fc021929d1e621d24261951328ee19141ab82b501361f1c4c582eb025e02c429a80e28137026c2da80e482b31f54322947702b212fc021815b053a129434782eb008e403c3f482551f91056e1ab84bf00860a9409741598c8a0ad40ac8c0b0faa130c6f041598c8a0ad402387d5097e130ca7d87d5097e010ca3b868f016a4a3451940b58d1e011c021814d0faa51dc26183ed016a02c43f440b5816a0384045404382f6010a02cc3dd00b1055677b84951e59054e01d8a27092645f20a6c32b00721cba014cf0b293e00a2013c461004d05067aa801b05263bea054d161003611148b48fe504ba21e490782912182053c00d83df023a10948814061a51200dc03080a90456054c021818e81534a243e6814100060ad4987814d1cae055405486f50e4e4c3c51989e90db21b54129834e81534a240a087cd02aa0ad4987814d1cae000c03892290152102c5bf415589f6267409e414d9cf6047429c84fb13f90506347814080c34a240aa852302aa39ec03089af029a00da030c061006d05560a0928902aa018429c415582821bd427f846c82834a2401b403d8d56050401e849323c905461a68119125d04be12f811c81f71ba407d81e9025d052e06f801a8097012c11741498bb252c20a2c7af02fd0436359810c805300a47c640dd82c60372044c08901a5050e3e3805a827f06744f641378b9a1602059c215037501ce059807282670bc40e08063088a006a098c69104ed04beabd959e824f13d42a9408d9b122eda035c06b16b602b40464093812630a2032c0652191042e71888d3122e21643da8363028a3bcc09c837f288103be14a8f828147081488540238d761b6c35d869b0f861dcc39d8127090e00549d4802329ae0074a4d93ad05aa0fe40518245021603bc186812e82171f0c35d949b25120fbc004851f12de062c25981610686042a097c6bb06da0b9c5ad8c8700ba483417941278d7613ec18693a9048a24bc5ad8c87024e017408f852f15f5049e5ad8c87076632da092c00300a9009601284e0803300640de4123803210b206ec01901b9045e00c8a6680d700640354073803201ca080c0250201043e012824082170094241410780323802082c0190d51040e00c948e81ff00642e240fd80320c52079c025034d03c600c863081d700641dd40e580320f42071c01902b9037e00c812481b3006470f40d5804a0562010c0190041034e00c8a9c8187006454940b580322a62055c0250b8d027600c8abe811b0064563408b80322a9203cc01914f9010600c84d68077289c24e8ba6804f4c3c0c68027066d006e7b18efd1ebe127400d8f5909fa05a200dcefd1ec6126c00d84f502d1006e00d808d1e4e1024020801b011a06dc793401b9dfa0bd47a5808d1e4e3bf420483df1e6e04747b1849b003601e4085803a80f3113c02fc01909a900ee77e84a50966022a00dc07900c617d40468f271dfa00ec2e784091eb6006c208809d10f21c1c9078f6500be))) (q (q (ReplayFast.packedGroup 6 0xda003cafb000e00b40148011009600e42b38559008202d401e4039800e00b401480110096011420680e100720894943873b0c3d0116003802d005201e4008804b0162010440880391ff60f241db8033057a017a016c079000e0044025821d016211942b2865302ea234405b80bd017e225c02a804d094219d4036401180f2001c05880090052194c00885dd0081004600380090052194c03c80b1004a16cc01e855f2051001e003802d00222d1c298802e80871eb42b583cf025a2404494933a802300b4328801100f202c4004852d03be40a2016c651000e2c0c03c80110162002429590290a3e0c9c30b902d01ee1a9c805892f0dbe110408c901280230094008802d00122c22016c007160500462d980891602001c581855f00221c0432884bd0136010a008c001000e14b4581400780f202c40108587001a014c57f80790146001c45988cf2a85001e03c8651008a10f400385650022119c053802d0a622d34aa188d111aa225c030849e805b01e410e80fb0a622d32008c0db0cea161c03e40078ca204d410e87b925da03b4904959d2b2e23440f480b90176001c3c3865b0cb2210c44b8011094612842e7802d08ce0c5c28940458ca20112029c5870a4200ba022c04500f202c4029406d88ce01f2029c07900a6159c64b932b0792003a029c587005e00345728053152a1cf44668aeb00da115c805406d8b0e01e40068409125e12cc809807f00c308743dc87fd11ea03a40738681000e184c4fc405380f205cc56c8957087a129410e87b925da03b490495972b3a234c46887870cb619640f480b90176001c45a8897094612842e78467005a1ddc20d842f0a262b8a022c65100f202c42ac902880874b0c8f7403380da14bc0618061008a01b410a803300a612f40018081018a2f4c2968be325124c3c00d8357018e1eac28f80431d261d6c6c1403380da1294295803280c301b42958bd700da14b4063864d00c24b0c02391ee818f01b40048be4818b0f8c012406d80ce01b43288bd680db01b40238bd680db2f5c5ef806d001e030a05ac0a7269d003e3dc821d25da565c6b180b12412234c46788d111b64a143c387830cba196c32c959d10be22f4421889703ca07a405c80bb000e128425183fd088a173c008802d0a8a11f46588895112602d441282c9032e003c34f402d909e4e6c23e4011846e08ec14b400f8b9e11141fe80c5106a02d4a87829704760e44008800f08fa224401688e510f205244d18108801f151400789070291031644a890f08fa05242a240b5908220d413a950f052d01b65ef87b90c9e030c10e80b5018e4bb499f95971ac601b44689285077219642e68843112e2f5c0588145018a128c05c8007088a032c4b38296819720fc13a40c78e9a032c2d986ac816b2f7c1f58bd2810f11840a04057933a0e3a011c47100ae021a004c52b0a5e1aec36e84ff0a3e13ec004930f00ee008c0a880de816722dc1ce40a7804a4eb4a4d87c5044a0b540ea40a5800a27ea051c587005d0286a0b813917d900d606780668007000c01a409d80060712033c00300cd026e001845280e7000c039409380061afa047c0030c4d02260018102810b000c1da407d800603f2038c0031b7901be001866e80c3000c6d4405f80062c6a02ac0031619014e0018c98809b000c59f404b80062d12022c0031625010e0018c9a8083000c574403d80062d0a01dc0031a9900e60018b20806f000c5da40338006017a017c003006d00a60018b4a804b000c0534021800608ba00cc6dd019100360208003805e003449780030032115c01280330042015409e80c70575008627e8039005e1a2c22b802502e212ec4fa84fb00060d0410091f7001a1a3c17180c9004200a401e402180420096012800d000608041a0803909fa47dc017868f007a075c17184fb019200a435d8019008e14bc0e9838b027e23f419882d1014620b4102920f284e465a014c68f000600bc33c82b503b6011c07281d30fd2059c7e4402589fa075c006868f08ae00e400183410032049402380e50fd10066298800d0a5a0064017892f004300cc15d401980061c64098868b02e2010c38f802f06fa0064010854e8033000c063802f0246008400c81c70392487c2ae4021856a000c1008039074e02843c7400d8042000c00680c706ae3792010c52f001b00845ad800d004a0914261800306ae19e461580d3186e02fc01480852b7a302a014c00d00422d6c01282270f9614ac0218c1b01120ad40b4843306520b3a012c52b01bd00360108b5b0006009406f845706220032012c02500e230dc01d8029000500ee01282b500060fbc0108b5b07962f5c00282b680530d0400d40259816000c1ab8de08043000c0108c0b0a0e0d5c1e1951d0036037c2648c3080430084001807106fa00942988043029500961e783c91929008601080250052000c295852108ae003427f8e15259500a621e800315f600a422b800d09fe11cc5eb4029800601c40d8868f0cf20b8c002836f074e35fc06980e5186e01f41e7816a80432bec0148c0b00060d5c0d883c3004221cc3ff81b100060d5c06980e5286e02cc61884c9183500a601d80290006302c57d8357008a130c6f2404599d202740528d1a80770094014c4bf1855009600180710086037c00d83c901820f3c0028c94800700940ac8029025e) (ReplayFast.packedGroup 5 0x2bc0078e2104e2306c0588047053100d60148701004a003c1ae812b1b55009e01487012586003c00a9289004d00be0148701004a4b0c00780151c4205c49448005074d0026004802e80571c0401a4023801e03048fb802302220e4a00ac02b005e00e4020802505520a9c94483f107de001494681b7243e48540198253022a04cc00a85af04fa373c066404180521c040d2802f0012021402080330d6e07bc01a84ff06220332020c0290e0206940178009010a026c01c80c1053a0b8c01e83cf283a045a01ec03d08e2483c416950f00ca376c7d7403d801e04448504039a61e00ae297802e8023007400880f08053092401740279c4205c2007c00f05b20082007c00f004a08cc3e7832907be4a240db8517000a0244019801f821a007c068914b0516445a00fc10d1fb60c247ca401d88e6001a007c01d0c1201a4135800f00f9007600780390019002e01483f107de002a00dc0011612316c0c08c4c803314cc003400b80160164019400f80360bac0078013836e0e9a007c02500360bac94483a7004e49cc9ea85e728da4a34171831b029e004c4ca831100ee006427986cd003a09b405587090c82001c0b6805d00ce3324a8080eb150601c4041800e803b006c175802500420e9c93993d5063600749448311003226540a7928d04ca00bc29982850c5e3324173401d808239bc00dc04100420ab400d8075011d006e0208049242a001490585af008a00841568025251a0bac0a7928900360fd40f8802b13e2016c1d2801d003e00f42438127019100ae048802500960144029946b01f200aa029c06b012629a481440518e0e271c0728972809703d4031402b81221aec0258b7f00a22d6a00dc041004a012490a800525120bac0a78091241616bc2d68045251a044c01082ab0f1a0fcc08387c50036098c01584df0192012c27a8b5b01e61d0c028c20701ca3fea00dc0250f8a041c946802705d632a413686cf00a2007424394ab00962d6c142820702c6006c125831880970b9c1f3870707550126020804500420aac1568025251a009c1758013002a012402583f107e6041c02989fb04da03242db8ad30899014e0a78021004a1c24003804d0192137c11a8984809b027c019404b8082012400b80150026008415582ad004a0bac0258007009a099402982530b5e01541a181a9090e0fbc2a6896e80ab00cc01082ad029e016c04f405380920054064824f0696043a026c9fb04da03242db8607071e492c243404b804e1c2411580a507e9011602081f703ad010617583a6807b1f24872805680731ddc010403785620082016c2a7004100a617e832f006500462118bb1011a)) (q (ReplayFast.packedGroup 4 0x440a002c75b1aca006a000c033087a0fc41f78005088e008401680c1009e105414e896f01aa06940008023007a042c5fa83cf16a5007ea35801105c6007c01383ef071200b4215401f85c6008401682a9003e025c2138095061202a4031401f87e20262008c5872956053c04883a7000a00cc00e84c70021005600c8587002a008200cc52b0032007c298803a803f006400f852b000200a4a908c5a80330064380801f0a56148400580dd0056019c3d9808b188e316c05686e9028e1f140178033023e0f2402691831d8e1acc0ca92e7189d00be01086dd28d60052015c0670053193c04580431861007e2958b630017089400f800b03a9009e01f91868017002c0d08a630b5e38340eb401f804e007c005800508aa1e440078036804f089489f400b844a44fc18883a700420aa4005813b003d002e6e7800a803f007c001822503aa14ac0d08015802a003200fc01f074e0894219401f806608949ea82531ca216bc2d88dcf13ea073c16f801f0121000e0018020802b000c0078e21253a279a004c003010e10f414e800f22e2441c8c285cf1b2a104a001c025000600a438092c30056009c00a81a500c600140db921f0066271c1ad4003800600240ab4003801200bc01a80330052000c3d98c2907961adc01c8c1d285223ec33188f88073) (q (ReplayFast.packedGroup 3 0x14c400a800b28d600140038009009a003626f862e80130f3c2b491ab00e63fea002c007009a137c588400188ae148400c8531002a002c00086b309fe13cc0598013287a37c403794e5000e251406b858f125e234c5ad891708e601ec019809309be0282000c521003214c400a946b00de000408d8005116e107c690894f000d001600c8587000213d490f83a7001a035c4f38020800300540009573019200cc4298253242a16c400b89ee8003002c00c80150a6251ac00885210b0e118421e8397003e00cc26f8e110002109c013809d022602740a08031001e008414e80090646104c43c887f241e2394002806308e2) (ReplayFast.packedGroup 1 0x1280030a66005400c800b0a62000400384ff1be2001400e8009001a00ca003c0010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31124 : (runProg 6 (evenMask 217) (s31124,get4 s31124 0) p31124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h70 h84 h86 h88 h94 h102 h104 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R (R Z6991 u70 70) u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4412,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5254 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6198,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z159,Z3639,Z7129,Z159⟩,⟨(R u22 Z1081 22),Z4741,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1918 u102 102),Z5538,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6524 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,(R Z7296 u94 94),(R u1 Z421 1)⟩,⟨Z1303,(R (R Z4932 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u106 Z2182 106),Z5776,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3071,(R Z6722 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z605,Z4132,(R (R Z7683 u110 110) u118 118),Z605⟩,⟨Z1439,Z5144,Z1439,Z1439⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6007,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6870 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R (R Z7023 u70 70) u110 110),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4520 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1774,(R (R Z5272 u20 20) u84 84),Z1774,Z1774⟩,⟨(R Z2672 u20 20),Z6244,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z7177 u94 94),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z4778 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1948 u40 40),Z5581,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6564 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z480,Z3866,Z7431,Z480⟩,⟨Z1330,Z5009,Z1330,Z1330⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5806 u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3114 108),Z6749,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4198 u20 20) u84 84),(R Z7711 u94 94),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R Z5164 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R (R Z6897 u70 70) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R Z7049 u110 110),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4584,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R (R Z5290 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6304,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3737,(R Z7227 u94 94),(R u15 Z314 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4870 u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u104 Z2063 104),Z5684,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2990 u42 42),Z6608,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z512,Z3980,Z7577,Z512⟩,⟨Z1371,Z5047,Z1371,Z1371⟩,⟨Z2303,Z5853,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6790,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,(R (R Z4231 u20 20) u84 84),(R Z7746 u118 118),Z691⟩,⟨Z1513,(R (R (R Z5213 u20 20) u84 84) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z6917 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,Z7104,(R u65 Z115 65)⟩,⟨(R Z941 u20 20),Z4676,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5312 u20 20) u84 84),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u63 Z2820 63),Z6440,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3771,Z7262,Z354⟩,⟨Z1287,(R Z4912 u102 102),Z1287,Z1287⟩,⟨Z2096,Z5748,Z2096,Z2096⟩,⟨Z3013,(R (R Z6695 u110 110) u118 118),Z3013,Z3013⟩⟩,⟨⟨Z562,Z4068,(R Z7633 u94 94),Z562⟩,⟨Z1401,(R (R Z5068 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2357,(R Z5938 u110 110),Z2357,Z2357⟩,⟨Z3198,(R Z6836 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),Z4320,(R Z7812 u110 110),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5232 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6156 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R (R Z6969 u70 70) u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6998 u70 70),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),Z4440,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R (R Z5258 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6211,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3649,Z7136,(R Z167 u20 20)⟩,⟨(R u22 Z1085 22),(R (R Z4751 u20 20) u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1923,Z5546,Z1923,Z1923⟩,⟨(R u104 Z2891 104),Z6534,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z429,Z3843,(R Z7343 u94 94),Z429⟩,⟨Z1307,(R (R Z4936 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨(R Z3092 u44 44),(R (R Z6729 u70 70) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4152,(R Z7688 u94 94),(R u108 Z609 108)⟩,⟨(R Z1444 u84 84),(R Z5148 u102 102),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2470,(R Z6016 u110 110),Z2470,Z2470⟩,⟨(R u63 Z3244 63),(R Z6881 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R (R Z7032 u70 70) u110 110) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z4548,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1788,(R (R Z5276 u20 20) u84 84),Z1788,Z1788⟩,⟨(R Z2696 u84 84),Z6256,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R Z7191 u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R (R Z4782 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1990,Z5606,Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6572,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z488,Z3878,(R Z7441 u94 94),Z488⟩,⟨(R Z1337 u94 94),Z5015,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2278 108),(R Z5811 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3124,Z6754,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4206 u20 20) u84 84),(R (R Z7727 u94 94) u110 110),(R u79 Z658 79)⟩,⟨Z1501,Z5180,Z1501,Z1501⟩,⟨(R u49 Z2520 49),(R Z6064 u70 70),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),(R Z6901 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R Z7057 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z881 22),(R Z4601 u102 102),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u108 Z1846 108),(R (R Z5300 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u22 Z2762 22),Z6314,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R Z7238 u94 94),(R u15 Z320 15)⟩,⟨Z1254,(R Z4875 u102 102),Z1254,Z1254⟩,⟨(R u104 Z2073 104),Z5707,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2995,(R Z6623 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z524 15),Z4000,(R Z7585 u94 94),(R u15 Z524 15)⟩,⟨Z1381,Z5054,Z1381,Z1381⟩,⟨Z2338,Z5865,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z6817,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R (R Z4238 u20 20) u84 84),(R Z7766 u118 118),Z695⟩,⟨(R u22 Z1517 22),(R (R Z5219 u20 20) u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2541,Z6108,Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R (R Z6928 u70 70) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z7114 u110 110),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),Z4696,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1873,Z5465,Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z6456,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3794,(R Z7268 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1291,Z4918,Z1291,Z1291⟩,⟨(R Z2107 u42 42),(R Z5753 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6703 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,Z4084,(R (R Z7641 u94 94) u118 118),Z576⟩,⟨Z1410,(R (R Z5072 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2364,Z5960,Z2364,Z2364⟩,⟨Z3202,Z6840,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),Z4352,(R Z7837 u110 110),(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5237 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2577 113),(R Z6163 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3351,(R Z6973 u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R Z7006 u70 70),(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4468,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1735,(R (R Z5263 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2655,(R Z6220 u110 110),Z2655,Z2655⟩⟩,⟨⟨(R Z191 u84 84),Z3666,(R Z7150 u118 118),(R Z191 u84 84)⟩,⟨(R u22 Z1095 22),Z4766,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1932,(R Z5554 u102 102),Z1932,Z1932⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6547,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R Z7360 u118 118),(R u65 Z446 65)⟩,⟨Z1314,Z4975,Z1314,Z1314⟩,⟨(R Z2214 u44 44),Z5788,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6736,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,Z4169,(R Z7694 u94 94),Z618⟩,⟨Z1452,Z5155,Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z6027,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6885 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R (R Z7036 u70 70) u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4559,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1809,Z1809⟩,⟨Z2700,Z6272,Z2700,Z2700⟩⟩,⟨⟨(R u22 Z263 22),Z3706,Z7199,(R u22 Z263 22)⟩,⟨Z1181,(R Z4859 u102 102),Z1181,Z1181⟩,⟨(R Z2002 u40 40),Z5653,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R Z6588 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z498 106),Z3882,Z7450,(R u106 Z498 106)⟩,⟨Z1341,(R Z5021 u102 102),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5815 u102 102),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3128 63),Z6761,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4213 u20 20) u84 84),(R Z7731 u94 94),Z671⟩,⟨(R u22 Z1505 22),Z5188,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2527 113),(R Z6080 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6907 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7072,Z88⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4612 u102 102),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u104 Z1851 104),(R (R Z5304 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2769 22),Z6340,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R (R Z7246 u94 94) u118 118),(R u79 Z335 79)⟩,⟨Z1262,Z4894,Z1262,Z1262⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5715,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R Z6659 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4028,(R Z7595 u118 118),(R u79 Z543 79)⟩,⟨Z1390,(R (R Z5059 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2343 u110 110),Z5871,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3184,(R Z6825 u110 110),Z3184,Z3184⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4244 u20 20) u84 84),Z7773,(R (R Z719 u70 70) u110 110)⟩,⟨Z1553,(R (R Z5223 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z6128 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3316,(R Z6936 u70 70),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7119 u94 94),(R u65 Z130 65)⟩,⟨Z1023,Z4716,Z1023,Z1023⟩,⟨Z1885,Z5507,Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z6494 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3810,Z7280,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R (R Z4923 u20 20) u84 84),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5758 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6711 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4098,(R Z7650 u118 118),(R Z588 u44 44)⟩,⟨Z1423,Z5111,Z1423,Z1423⟩,⟨(R Z2373 u42 42),Z5984,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6847,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4376,(R (R Z7851 u110 110) u118 118),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R (R Z5244 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2596 49),Z6174,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R (R Z6980 u70 70) u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z7012 u70 70) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4496,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1761 u102 102),(R (R Z5267 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R Z6227 u118 118),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z3677,(R Z7170 u118 118),(R u1 Z200 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z4773 u20 20) u84 84),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1942,Z5563,Z1942,Z1942⟩,⟨(R u49 Z2929 49),Z6558,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R Z7421 u118 118),(R u65 Z452 65)⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨(R u108 Z2224 108),(R Z5793 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R Z6744 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4184,(R Z7702 u94 94),(R u15 Z632 15)⟩,⟨Z1491,(R Z5160 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6036 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7043,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4576,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R (R Z5286 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2712 49),(R Z6288 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3722,Z7218,(R u15 Z302 15)⟩,⟨(R u88 Z1228 88),Z4865,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2009 104),Z5668,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2986 u42 42),(R Z6596 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3934,(R (R Z7484 u110 110) u118 118),(R u106 Z503 106)⟩,⟨Z1366,(R Z5028 u102 102),Z1366,Z1366⟩,⟨(R u108 Z2293 108),Z5825,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3151 127),Z6781,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7737 u110 110),Z686⟩,⟨(R u22 Z1509 22),(R (R Z5208 u20 20) u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2531 113),(R Z6090 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z6913 u70 70) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7081,(R u1 Z92 1)⟩,⟨(R Z915 u86 86),Z4628,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u104 Z1856 104),(R (R Z5308 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),(R Z6408 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,Z7254,(R u79 Z344 79)⟩,⟨Z1268,Z4906,Z1268,Z1268⟩,⟨(R u104 Z2081 104),(R Z5724 u102 102),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u106 Z3007 106),(R Z6667 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4052,(R (R Z7628 u110 110) u118 118),(R u79 Z551 79)⟩,⟨Z1395,(R (R Z5063 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2350,Z5890,Z2350,Z2350⟩,⟨Z3194,(R Z6829 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z4248 u20 20) u84 84),Z7795,(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5227 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6139,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z6945 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z148,Z3632,(R Z7125 u94 94),Z148⟩,⟨(R Z1071 u86 86),Z4732,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1894,Z5532,Z1894,Z1894⟩,⟨Z2859,(R Z6500 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R Z7289 u110 110),(R u1 Z408 1)⟩,⟨Z1299,(R (R Z4927 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u106 Z2172 106),Z5763,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3061 127),(R Z6716 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z594,Z4116,Z7659,Z594⟩,⟨Z1430,Z5136,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6855,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4392,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5248 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6188,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3393,(R (R Z6986 u70 70) u94 94),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3410,(R Z6992 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4424,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5255 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6200,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z163,Z3641,(R Z7133 u110 110),Z163⟩,⟨(R u22 Z1082 22),(R Z4742 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1919 u102 102),Z5539,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6528 u94 94) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3832,(R Z7332 u94 94),(R u1 Z423 1)⟩,⟨Z1304,(R (R Z4933 u20 20) u84 84),Z1304,Z1304⟩,⟨(R (R u106 Z2187 106) u110 110),Z5779,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3073,(R Z6723 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z606 108),Z4136,(R Z7684 u110 110),(R u108 Z606 108)⟩,⟨(R Z1441 u84 84),Z5145,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6008,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6878 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R Z7024 u70 70),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4522,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1783,(R (R Z5273 u20 20) u84 84),Z1783,Z1783⟩,⟨(R Z2673 u20 20),Z6248,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7184 u110 110),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z4779 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1950 u40 40),Z5583,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3868,(R Z7432 u118 118),(R Z481 u42 42)⟩,⟨Z1334,Z5010,Z1334,Z1334⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5807 u102 102),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),Z6751,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4200 u20 20) u84 84),(R (R Z7719 u94 94) u110 110),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),Z5166,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2516 49),(R (R Z6059 u70 70) u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3259 127),(R Z6898 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7050,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4588,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R Z5291 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z6310,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3741,Z7235,(R u15 Z315 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4872 u102 102),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u104 Z2064 104),Z5699,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2991 u42 42),(R Z6615 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3982 u20 20) u84 84),(R Z7578 u94 94),(R u15 Z513 15)⟩,⟨Z1375,Z5048,Z1375,Z1375⟩,⟨Z2304,Z5854,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z6791 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R (R Z4232 u20 20) u84 84),Z7747,Z692⟩,⟨(R u22 Z1514 22),(R (R Z5214 u20 20) u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2537 113),(R Z6099 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),(R Z6920 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R Z7105 u118 118),(R u65 Z116 65)⟩,⟨Z960,Z4680,Z960,Z960⟩,⟨(R u104 Z1863 104),Z5421,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2826 63),(R Z6442 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3773,(R Z7263 u118 118),Z364⟩,⟨Z1288,Z4915,Z1288,Z1288⟩,⟨Z2102,Z5749,Z2102,Z2102⟩,⟨Z3018,(R (R Z6696 u110 110) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4072,(R Z7634 u94 94),Z565⟩,⟨Z1404,(R (R Z5069 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2358,Z5942,Z2358,Z2358⟩,⟨Z3199,(R (R Z6837 u94 94) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),Z4324,(R (R Z7813 u110 110) u118 118),(R u15 Z731 15)⟩,⟨Z1606,(R (R Z5233 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2571 113),Z6159,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3326,(R Z6970 u70 70),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R (R Z6999 u70 70) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4448,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1724,(R (R (R Z5259 u20 20) u84 84) u102 102),Z1724,Z1724⟩,⟨Z2645,Z6212,Z2645,Z2645⟩⟩,⟨⟨(R Z188 u84 84),Z3651,Z7142,(R Z188 u84 84)⟩,⟨(R u22 Z1086 22),Z4757,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1929,Z5547,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6536,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R (R Z7349 u94 94) u110 110),(R u65 Z434 65)⟩,⟨Z1308,Z4956,Z1308,Z1308⟩,⟨(R Z2210 u44 44),Z5785,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3093,(R Z6730 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z610 108),(R Z4156 u102 102),(R Z7689 u94 94),(R u108 Z610 108)⟩,⟨(R Z1445 u84 84),Z5152,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6020,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z6882,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R (R Z7033 u70 70) u110 110),(R u65 Z34 65)⟩,⟨(R u79 Z790 79),(R Z4553 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1789,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1789,Z1789⟩,⟨(R Z2697 u84 84),Z6260,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u22 Z259 22),Z3701,Z7192,(R u22 Z259 22)⟩,⟨(R u88 Z1161 88),(R (R Z4783 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1996,(R Z5608 u102 102),Z1996,Z1996⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3879,(R (R Z7442 u94 94) u118 118),(R u106 Z489 106)⟩,⟨Z1338,Z5018,Z1338,Z1338⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5812 u102 102),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3125 63),Z6755,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4208 u20 20) u84 84),(R (R (R Z7728 u94 94) u110 110) u118 118),(R u79 Z659 79)⟩,⟨(R u22 Z1502 22),Z5182,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2524 49),(R Z6068 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6902 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7066 u118 118),(R u65 Z70 65)⟩,⟨(R u22 Z882 22),(R Z4604 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1847,(R (R Z5301 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u22 Z2763 22),Z6316,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3749,(R Z7240 u94 94),(R u79 Z328 79)⟩,⟨Z1259,Z4877,Z1259,Z1259⟩,⟨(R u104 Z2074 104),(R Z5708 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z2997 106),(R Z6624 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4012,(R (R Z7586 u94 94) u118 118),(R u15 Z525 15)⟩,⟨Z1382,Z5055,Z1382,Z1382⟩,⟨Z2339,Z5868,Z2339,Z2339⟩,⟨Z3175,(R Z6818 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z696,(R (R Z4239 u20 20) u84 84),Z7767,Z696⟩,⟨(R u22 Z1518 22),(R (R Z5220 u20 20) u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2542 49),Z6112,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R Z7116 u118 118),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),Z4700,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1875,Z5469,Z1875,Z1875⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3797,(R Z7270 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1292,Z4919,Z1292,Z1292⟩,⟨(R Z2108 u42 42),(R Z5755 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6704 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z577,(R Z4086 u102 102),(R Z7642 u94 94),Z577⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨Z2368,Z5962,Z2368,Z2368⟩,⟨Z3203,(R Z6844 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),Z4356,(R (R Z7838 u110 110) u118 118),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5238 u20 20) u84 84) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u118 118),(R Z6164 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3352,(R Z6974 u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z7007 u70 70) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R Z4478 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1736 u42 42),(R (R Z5264 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6222,Z2658,Z2658⟩⟩,⟨⟨(R Z192 u84 84),Z3668,(R Z7161 u118 118),(R Z192 u84 84)⟩,⟨(R u22 Z1096 22),(R (R Z4770 u20 20) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1933,(R Z5555 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6548,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R (R Z7393 u110 110) u118 118),(R u65 Z447 65)⟩,⟨Z1316,Z4976,Z1316,Z1316⟩,⟨Z2215,(R Z5790 u102 102),Z2215,Z2215⟩,⟨(R Z3097 u44 44),(R Z6737 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4172,(R (R Z7695 u94 94) u118 118),(R u15 Z621 15)⟩,⟨Z1470,Z5156,Z1470,Z1470⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6031 u70 70),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z6886 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7040,(R u1 Z38 1)⟩,⟨(R u79 Z794 79),Z4560,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1812,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6279 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3716,(R Z7200 u118 118),(R u22 Z267 22)⟩,⟨(R u88 Z1216 88),Z4862,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2004 104),(R Z5654 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,Z6592,Z2965,Z2965⟩⟩,⟨⟨Z499,Z3883,(R Z7451 u118 118),Z499⟩,⟨Z1343,(R Z5024 u102 102),Z1343,Z1343⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5816 u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3137 63),(R Z6762 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z678,(R (R Z4214 u20 20) u84 84),(R (R Z7732 u94 94) u118 118),Z678⟩,⟨Z1506,Z5189,Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R (R Z6085 u70 70) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6908 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,Z7074,(R u1 Z89 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4616 u102 102),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1852 108),(R (R Z5305 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u22 Z2773 22),(R Z6344 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R Z7247 u94 94),(R u79 Z340 79)⟩,⟨Z1264,Z4899,Z1264,Z1264⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5716,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3004,(R Z6660 u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z544 79),Z4032,Z7596,(R u79 Z544 79)⟩,⟨Z1392,(R (R Z5060 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2344 u110 110),Z5872,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3188,Z6826,Z3188,Z3188⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4245 u20 20) u84 84),(R Z7791 u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5224 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6132,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,(R Z6937 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z7120 u94 94),Z139⟩,⟨(R u22 Z1025 22),Z4720,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1887,Z5517,Z1887,Z1887⟩,⟨(R u127 Z2850 127),(R Z6495 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3820,Z7282,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1296,(R (R Z4924 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5759 u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6712 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4100,Z7651,(R Z589 u44 44)⟩,⟨Z1424,Z5114,Z1424,Z1424⟩,⟨(R Z2374 u42 42),(R Z5988 u94 94),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z6848,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4380,(R Z7852 u118 118),(R u79 Z743 79)⟩,⟨(R u88 Z1652 88),(R (R Z5245 u20 20) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2597 49),Z6176,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R Z6981 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7013 u70 70),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4508,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1765,Z1765⟩,⟨(R Z2669 u20 20),(R Z6228 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7171,(R u1 Z201 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R (R Z4774 u20 20) u84 84),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1943,Z5574,Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6560,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z459,Z3862,(R Z7423 u94 94),Z459⟩,⟨Z1323,Z4999,Z1323,Z1323⟩,⟨Z2235,(R Z5794 u102 102),Z2235,Z2235⟩,⟨(R u108 Z3109 108),Z6745,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4188,(R (R Z7703 u94 94) u118 118),(R u15 Z634 15)⟩,⟨Z1492,(R Z5161 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2510 49),(R Z6038 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z6891 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7044,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4577,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R Z5287 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6291,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3724,(R Z7223 u110 110),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4866,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2029,Z5669,Z2029,Z2029⟩,⟨Z2987,Z6599,Z2987,Z2987⟩⟩,⟨⟨(R u106 Z504 106),Z3942,(R Z7486 u118 118),(R u106 Z504 106)⟩,⟨Z1367,Z5030,Z1367,Z1367⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6782 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,(R (R (R Z4220 u20 20) u84 84) u102 102),(R Z7739 u118 118),Z688⟩,⟨Z1510,(R (R Z5209 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6092 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R Z6914 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R Z7096 u94 94),(R u1 Z100 1)⟩,⟨Z917,Z4632,Z917,Z917⟩,⟨(R u104 Z1857 104),(R (R Z5309 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),Z6416,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,(R Z7255 u118 118),(R u79 Z346 79)⟩,⟨Z1283,Z4907,Z1283,Z1283⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5740,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z3008 106),(R Z6668 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4054 u20 20) u84 84),(R Z7629 u110 110),(R u79 Z555 79)⟩,⟨Z1397,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1397,Z1397⟩,⟨Z2351,Z5918,Z2351,Z2351⟩,⟨Z3195,(R Z6830 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4250 u20 20) u84 84),(R Z7796 u118 118),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5229 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6140,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,(R (R Z6960 u70 70) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z150,Z3633,(R (R Z7126 u94 94) u118 118),Z150⟩,⟨(R Z1072 u86 86),Z4733,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1896,(R Z5533 u102 102),Z1896,Z1896⟩,⟨Z2860,(R Z6512 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R Z7290 u118 118),(R u1 Z411 1)⟩,⟨Z1300,(R (R (R Z4928 u20 20) u84 84) u102 102),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5764,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6719 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4120,(R Z7663 u110 110),Z599⟩,⟨Z1432,Z5137,Z1432,Z1432⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5996,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6859 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4400,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5249 u20 20) u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6192 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,(R (R (R Z6988 u70 70) u94 94) u110 110),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z6993 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4432,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5256 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6202,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3642,Z7134,(R Z164 u20 20)⟩,⟨(R u22 Z1083 22),Z4747,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1920 u102 102),Z5541,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6531 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3837,Z7333,(R u1 Z424 1)⟩,⟨Z1305,(R (R Z4934 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2189,Z5780,Z2189,Z2189⟩,⟨Z3082,(R (R Z6727 u70 70) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z607 108),Z4140,(R Z7685 u118 118),(R u108 Z607 108)⟩,⟨(R Z1442 u84 84),Z5146,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6014 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7025 u70 70) u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4534,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1786,(R (R Z5274 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2694,(R Z6250 u94 94),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R Z7186 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R (R Z4780 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z5599 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3874,(R Z7434 u94 94),(R Z483 u42 42)⟩,⟨(R Z1335 u94 94),(R Z5012 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5809 u102 102),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),Z6752,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4202 u20 20) u84 84),(R Z7720 u94 94),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),Z5167,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2517 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3260 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,(R Z7051 u118 118),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R (R Z5298 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2745 113),Z6311,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3742,(R Z7236 u118 118),(R u15 Z317 15)⟩,⟨Z1235,(R Z4873 u102 102),Z1235,Z1235⟩,⟨(R u104 Z2065 104),Z5701,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z6616 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3984 u20 20) u84 84),(R Z7580 u94 94),(R u15 Z518 15)⟩,⟨Z1376,Z5051,Z1376,Z1376⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6807 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,(R (R Z4234 u20 20) u84 84),(R Z7763 u110 110),Z693⟩,⟨(R u22 Z1515 22),(R (R Z5216 u20 20) u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2539 113),(R Z6100 u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3294 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7106,(R u65 Z117 65)⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨(R u108 Z1864 108),Z5451,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2829,(R Z6444 u118 118),Z2829,Z2829⟩⟩,⟨⟨(R Z375 u40 40),Z3774,Z7264,(R Z375 u40 40)⟩,⟨Z1289,Z4916,Z1289,Z1289⟩,⟨(R Z2104 u42 42),Z5750,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6700 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z567,Z4076,(R (R Z7639 u94 94) u110 110),Z567⟩,⟨Z1406,(R (R Z5070 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2362,(R Z5956 u70 70),Z2362,Z2362⟩,⟨Z3200,(R Z6838 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R Z4336 u102 102),(R Z7815 u118 118),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R (R Z5234 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6160,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R (R Z6971 u70 70) u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z7000 u70 70),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4452,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1733 u42 42),(R (R Z5260 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2647,(R Z6218 u110 110),Z2647,Z2647⟩⟩,⟨⟨Z189,Z3661,Z7144,Z189⟩,⟨(R u22 Z1093 22),Z4758,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1930,Z5548,Z1930,Z1930⟩,⟨(R u104 Z2902 104),Z6539,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7350 u94 94),(R u65 Z437 65)⟩,⟨Z1311,Z4963,Z1311,Z1311⟩,⟨(R Z2211 u44 44),Z5786,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3094 u44 44),Z6731,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4160,(R Z7691 u94 94),(R u108 Z611 108)⟩,⟨(R Z1446 u84 84),Z5153,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6022 u118 118),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6883 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7034 u70 70) u118 118),Z35⟩,⟨(R u79 Z791 79),(R Z4556 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1791,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1791,Z1791⟩,⟨(R Z2698 u84 84),Z6264,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u22 Z261 22),Z3703,Z7193,(R u22 Z261 22)⟩,⟨(R u88 Z1162 88),Z4816,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1998 u40 40),Z5611,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3880,(R Z7443 u94 94),(R u106 Z495 106)⟩,⟨(R Z1339 u94 94),Z5019,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5813 u102 102),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3126 63),Z6756,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4210 u20 20) u84 84),(R (R Z7729 u94 94) u110 110),(R u79 Z660 79)⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z6072 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6905 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,Z7067,(R u65 Z71 65)⟩,⟨(R Z888 u20 20),(R Z4606 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1848,(R (R Z5302 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2767,Z6328,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R (R Z7244 u94 94) u110 110),(R u79 Z331 79)⟩,⟨Z1260,Z4891,Z1260,Z1260⟩,⟨(R u104 Z2075 104),Z5713,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u106 Z3001 106),Z6627,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4016 u102 102),(R Z7587 u94 94),(R u15 Z531 15)⟩,⟨Z1388,Z5056,Z1388,Z1388⟩,⟨Z2341,Z5869,Z2341,Z2341⟩,⟨Z3177,Z6819,Z3177,Z3177⟩⟩,⟨⟨Z697,(R (R Z4240 u20 20) u84 84),(R Z7768 u118 118),Z697⟩,⟨Z1519,(R (R Z5221 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2543 49),Z6120,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z6934 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7117,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5471,Z1879,Z1879⟩,⟨(R u127 Z2841 127),Z6472,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3799,Z7271,(R (R Z379 u24 24) u40 40)⟩,⟨Z1293,Z4920,Z1293,Z1293⟩,⟨(R u106 Z2110 106),(R Z5756 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),Z6707,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,(R Z4088 u102 102),Z7644,Z579⟩,⟨(R Z1418 u20 20),Z5105,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2369 u42 42),Z5968,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6845,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z739 15),Z4368,(R Z7842 u118 118),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R (R Z5241 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6168,Z2594,Z2594⟩,⟨Z3355,(R (R Z6978 u70 70) u110 110),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R Z7008 u70 70),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1737 u42 42),(R (R Z5265 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2661,Z6224,Z2661,Z2661⟩⟩,⟨⟨(R Z193 u84 84),Z3670,(R Z7167 u110 110),(R Z193 u84 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z4771 u20 20) u84 84),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1934,(R Z5558 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z6555 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,(R Z7397 u118 118),(R u65 Z449 65)⟩,⟨Z1317,Z4980,Z1317,Z1317⟩,⟨(R u108 Z2217 108),(R Z5791 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6738,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4176,(R Z7696 u94 94),(R u15 Z622 15)⟩,⟨Z1471,(R Z5157 u102 102),Z1471,Z1471⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6032 u70 70),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3252 127),(R Z6888 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7041,(R u1 Z39 1)⟩,⟨Z810,Z4568,Z810,Z810⟩,⟨Z1813,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1813,Z1813⟩,⟨(R u49 Z2706 49),(R Z6280 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z269,Z3719,Z7215,Z269⟩,⟨(R u88 Z1217 88),Z4863,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2006 104),Z5660,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2966,(R Z6594 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u106 Z500 106),Z3885,Z7458,(R u106 Z500 106)⟩,⟨Z1363,(R Z5025 u102 102),Z1363,Z1363⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5823,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3138 63),Z6763,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z683,(R (R Z4215 u20 20) u84 84),Z7733,Z683⟩,⟨Z1507,Z5190,Z1507,Z1507⟩,⟨(R u113 Z2529 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6909 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R Z7078 u110 110),(R u1 Z90 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4617 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 Z1853 108),(R (R Z5306 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2774,Z6347,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z341 79),Z3761,Z7248,(R u79 Z341 79)⟩,⟨Z1265,Z4903,Z1265,Z1265⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5722 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u106 Z3005 106),Z6663,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4048,Z7604,(R u79 Z545 79)⟩,⟨Z1393,(R (R Z5061 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z5882,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3189,(R Z6827 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z4246 u20 20) u84 84),(R (R Z7792 u110 110) u118 118),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5225 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6135,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6943 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7122 u94 94),Z141⟩,⟨Z1049,Z4724,Z1049,Z1049⟩,⟨Z1892,Z5521,Z1892,Z1892⟩,⟨(R u127 Z2852 127),(R Z6496 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3823,(R Z7287 u110 110),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1297,(R (R Z4925 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5760 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6713 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z7656 u110 110),(R Z590 u44 44)⟩,⟨Z1426,Z5127,Z1426,Z1426⟩,⟨Z2401,Z5990,Z2401,Z2401⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6852 u110 110),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4384,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1655 u94 94),(R (R Z5246 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),Z6182,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z6982 u70 70) u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R (R Z7014 u70 70) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1770,(R (R Z5269 u20 20) u84 84),Z1770,Z1770⟩,⟨(R Z2670 u20 20),Z6231,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R Z7172 u118 118),(R u1 Z206 1)⟩,⟨Z1129,(R (R (R Z4775 u20 20) u84 84) u102 102),Z1129,Z1129⟩,⟨Z1944,Z5577,Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z6562 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z460,Z3863,Z7424,Z460⟩,⟨Z1328,(R Z5003 u102 102),Z1328,Z1328⟩,⟨Z2241,(R Z5802 u102 102),Z2241,Z2241⟩,⟨(R u108 Z3111 108),(R Z6746 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4194 u20 20) u84 84),(R (R Z7708 u94 94) u110 110),(R u79 Z645 79)⟩,⟨Z1493,(R Z5162 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2511 49),(R Z6040 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z6892 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7045,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4579,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,(R (R Z5288 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6292,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7224,(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4867,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u104 Z2061 104),Z5671,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),Z6600,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z505 106),Z3970,(R Z7488 u118 118),(R u106 Z505 106)⟩,⟨Z1369,Z5031,Z1369,Z1369⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6783,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R (R Z4222 u20 20) u84 84),Z7740,Z689⟩,⟨(R u22 Z1511 22),(R (R Z5210 u20 20) u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2534 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,Z7097,(R u1 Z103 1)⟩,⟨(R Z938 u20 20),Z4636,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1859 108),(R (R Z5310 u20 20) u84 84),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3765,Z7256,Z349⟩,⟨Z1285,Z4910,Z1285,Z1285⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R u106 Z3010 106),Z6672,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4056 u20 20) u84 84),Z7631,(R u79 Z556 79)⟩,⟨Z1398,(R (R Z5065 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2352,Z5922,Z2352,Z2352⟩,⟨Z3196,(R Z6831 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4252 u20 20) u84 84),(R Z7804 u110 110),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5230 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z6961 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z152,Z3635,(R Z7127 u94 94),Z152⟩,⟨(R Z1074 u86 86),(R (R Z4734 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨Z2870,(R (R Z6519 u94 94) u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),Z3829,Z7291,(R u1 Z414 1)⟩,⟨Z1301,(R (R Z4929 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5774,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6720 u70 70) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4122 u20 20) u84 84),(R Z7665 u118 118),(R u108 Z600 108)⟩,⟨Z1433,Z5138,Z1433,Z1433⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5998,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6860,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4404,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5250 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6194,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R (R Z6989 u70 70) u94 94),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R (R Z6997 u70 70) u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R Z4436 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5257 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6203,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3647,(R Z7135 u118 118),(R Z165 u20 20)⟩,⟨(R u22 Z1084 22),Z4749,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1922 u102 102),(R Z5542 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6532 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R Z7341 u118 118),(R u1 Z426 1)⟩,⟨Z1306,(R (R Z4935 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2203,Z5782,Z2203,Z2203⟩,⟨Z3086,(R Z6728 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z608,Z4144,(R Z7687 u118 118),Z608⟩,⟨Z1443,Z5147,Z1443,Z1443⟩,⟨Z2454,(R Z6015 u110 110),Z2454,Z2454⟩,⟨(R u63 Z3241 63),(R Z6880 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7031 u70 70) u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4538,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1787,(R (R Z5275 u20 20) u84 84),Z1787,Z1787⟩,⟨(R Z2695 u84 84),(R Z6252 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3697,Z7190,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R (R Z4781 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1989,Z5605,Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6570,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3875,(R (R Z7440 u94 94) u110 110),(R Z484 u42 42)⟩,⟨(R Z1336 u94 94),Z5013,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2274 108),(R Z5810 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,(R Z6753 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4204 u20 20) u84 84),(R (R Z7721 u94 94) u118 118),(R u79 Z657 79)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6063 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6900 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3534,Z7052,(R u65 Z65 65)⟩,⟨Z864,(R Z4600 u102 102),Z864,Z864⟩,⟨(R u104 Z1845 104),(R (R Z5299 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2750 u118 118),Z6312,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,Z7237,(R u15 Z318 15)⟩,⟨Z1247,(R Z4874 u102 102),Z1247,Z1247⟩,⟨(R u104 Z2066 104),Z5704,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u106 Z2994 106),Z6620,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3996,(R (R Z7584 u94 94) u110 110),(R u15 Z519 15)⟩,⟨Z1377,Z5052,Z1377,Z1377⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z6816 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R (R Z4236 u20 20) u84 84),(R (R Z7764 u110 110) u118 118),Z694⟩,⟨Z1516,(R (R Z5218 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6107,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z6922 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R Z7107 u94 94),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),Z4692,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z5464 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z6452 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3793,Z7266,(R (R Z376 u24 24) u40 40)⟩,⟨Z1290,Z4917,Z1290,Z1290⟩,⟨(R Z2105 u42 42),Z5751,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6702 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z568,Z4080,(R Z7640 u94 94),Z568⟩,⟨Z1407,(R (R Z5071 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2363,Z5959,Z2363,Z2363⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),Z4348,(R Z7817 u118 118),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R (R Z5236 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2576 113),(R Z6162 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3328,(R Z6972 u70 70),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R (R Z7005 u70 70) u110 110),(R u1 Z15 1)⟩,⟨(R u15 Z760 15),Z4456,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1734 u42 42),(R (R Z5262 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2652,(R Z6219 u110 110),Z2652,Z2652⟩⟩,⟨⟨(R Z190 u84 84),Z3665,(R Z7148 u110 110),(R Z190 u84 84)⟩,⟨(R u22 Z1094 22),Z4764,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1931,Z5550,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6540,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R (R Z7351 u94 94) u118 118),(R u65 Z440 65)⟩,⟨Z1312,(R Z4970 u102 102),Z1312,Z1312⟩,⟨(R Z2212 u44 44),Z5787,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3095 u44 44),Z6735,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z612,Z4168,(R (R Z7693 u94 94) u110 110),Z612⟩,⟨Z1447,Z5154,Z1447,Z1447⟩,⟨(R Z2477 u44 44),(R Z6023 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R Z6884 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7035 u70 70),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4557,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1796,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1796,Z1796⟩,⟨(R Z2699 u84 84),Z6271,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z262,Z3704,(R Z7198 u110 110),Z262⟩,⟨Z1171,Z4839,Z1171,Z1171⟩,⟨(R Z2001 u40 40),Z5643,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6587 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z497,Z3881,Z7444,Z497⟩,⟨(R Z1340 u94 94),Z5020,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5814 u102 102),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6760 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4212 u20 20) u84 84),(R (R Z7730 u94 94) u118 118),Z669⟩,⟨Z1504,Z5186,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6079 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R (R Z6906 u70 70) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3559,(R Z7071 u94 94),(R Z87 u70 70)⟩,⟨Z910,(R Z4608 u102 102),Z910,Z910⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5303 u20 20) u84 84),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u22 Z2768 22),(R Z6336 u110 110),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R Z7245 u94 94),(R u79 Z334 79)⟩,⟨Z1261,Z4893,Z1261,Z1261⟩,⟨(R u104 Z2076 104),Z5714,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3002,Z6628,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z539 79),Z4020,(R Z7593 u110 110),(R u79 Z539 79)⟩,⟨Z1389,(R (R Z5058 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z5870,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3182,Z6820,Z3182,Z3182⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4242 u20 20) u84 84),(R Z7772 u110 110),(R (R Z718 u70 70) u94 94)⟩,⟨(R u22 Z1520 22),(R (R Z5222 u20 20) u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2544 49),(R Z6125 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,(R Z7118 u94 94),(R u65 Z129 65)⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨Z1880,(R Z5478 u102 102),Z1880,Z1880⟩,⟨(R u127 Z2846 127),(R Z6480 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3800,(R Z7279 u110 110),(R u88 Z385 88)⟩,⟨Z1294,(R (R Z4922 u20 20) u84 84),Z1294,Z1294⟩,⟨Z2135,(R Z5757 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6708,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4092,(R Z7648 u110 110),(R Z587 u44 44)⟩,⟨Z1421,(R Z5106 u102 102),Z1421,Z1421⟩,⟨(R Z2370 u42 42),Z5970,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6846 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4372,(R (R Z7849 u110 110) u118 118),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),(R (R Z5243 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),Z6172,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z6979 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7010 u70 70),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4492,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z1753 106),(R (R Z5266 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2664,(R Z6226 u118 118),Z2664,Z2664⟩⟩,⟨⟨Z194,Z3672,(R (R Z7168 u110 110) u118 118),Z194⟩,⟨(R (R u22 Z1099 22) u24 24),(R (R Z4772 u20 20) u84 84),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1941,Z5562,Z1941,Z1941⟩,⟨(R u49 Z2927 49),(R Z6556 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R Z7412 u94 94),(R u65 Z450 65)⟩,⟨Z1318,Z4981,Z1318,Z1318⟩,⟨(R u108 Z2223 108),(R Z5792 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),Z6739,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4180,(R (R Z7701 u94 94) u110 110),(R u15 Z630 15)⟩,⟨Z1490,(R Z5159 u102 102),Z1490,Z1490⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6034 u70 70),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3253 127),(R Z6889 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7042 u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4572,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R Z6286 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3721,(R Z7216 u94 94),Z300⟩,⟨(R u88 Z1218 88),Z4864,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2007 104),(R Z5663 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,(R Z6595 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z501 106),Z3886,(R Z7459 u118 118),(R u106 Z501 106)⟩,⟨Z1364,(R Z5027 u102 102),Z1364,Z1364⟩,⟨(R u108 Z2287 108),Z5824,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3140 63),(R Z6768 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,(R (R Z4216 u20 20) u84 84),Z7735,Z684⟩,⟨(R u22 Z1508 22),Z5192,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2530 113),(R (R Z6088 u70 70) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z6911 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7080 u118 118),(R u1 Z91 1)⟩,⟨(R Z914 u84 84),(R Z4620 u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5307 u20 20) u84 84),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2806,Z6348,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3762,Z7249,(R u79 Z343 79)⟩,⟨Z1267,(R (R Z4904 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5723 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3006,Z6664,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z550 79),Z4049,Z7611,(R u79 Z550 79)⟩,⟨Z1394,(R (R Z5062 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2347,Z5887,Z2347,Z2347⟩,⟨Z3190,Z6828,Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z4247 u20 20) u84 84),(R Z7794 u118 118),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5226 u20 20) u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6136,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3319,(R (R Z6944 u70 70) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3620,(R (R Z7124 u94 94) u110 110),Z146⟩,⟨(R Z1070 u86 86),Z4728,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1893,Z5522,Z1893,Z1893⟩,⟨Z2855,(R Z6498 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3826,(R (R Z7288 u110 110) u118 118),Z406⟩,⟨Z1298,(R (R Z4926 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u106 Z2171 106),Z5762,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3056 127),(R Z6714 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4112,(R Z7658 u118 118),(R Z591 u44 44)⟩,⟨Z1427,Z5128,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5992,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6854 u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4388 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,(R (R Z5247 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6184,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R Z6983 u70 70) u94 94),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7015 u70 70),(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R Z4518 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1773,(R (R Z5271 u20 20) u84 84),Z1773,Z1773⟩,⟨(R Z2671 u20 20),Z6236,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z212 1),Z3683,Z7173,(R u1 Z212 1)⟩,⟨Z1148,(R (R Z4776 u20 20) u84 84),Z1148,Z1148⟩,⟨(R Z1947 u40 40),Z5580,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2935,(R Z6563 u118 118),Z2935,Z2935⟩⟩,⟨⟨Z471,Z3864,Z7425,Z471⟩,⟨Z1329,Z5008,Z1329,Z1329⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5803 u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3113 108),Z6747,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4196 u20 20) u84 84),(R (R Z7710 u94 94) u118 118),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R Z5163 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6056 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z6893 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z7047,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4580,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,(R (R Z5289 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2739 113),Z6298,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7226,(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4868 u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2062 104),(R Z5679 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2989 u42 42),Z6607,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z506,Z3976,(R Z7567 u94 94),Z506⟩,⟨Z1370,Z5033,Z1370,Z1370⟩,⟨Z2302,Z5836,Z2302,Z2302⟩,⟨(R u127 Z3154 127),Z6784,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R (R Z4224 u20 20) u84 84),(R Z7744 u110 110),Z690⟩,⟨Z1512,(R (R Z5212 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6916 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,Z7098,(R u1 Z104 1)⟩,⟨(R Z940 u20 20),Z4648,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5311 u20 20) u84 84),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u63 Z2815 63),(R Z6436 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3767,(R Z7261 u110 110),Z353⟩,⟨Z1286,Z4911,Z1286,Z1286⟩,⟨Z2095,Z5747,Z2095,Z2095⟩,⟨(R u106 Z3011 106),(R Z6692 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4064,(R Z7632 u118 118),(R u79 Z557 79)⟩,⟨Z1400,(R (R Z5067 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2356,Z5930,Z2356,Z2356⟩,⟨Z3197,(R (R Z6835 u94 94) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4316,(R Z7806 u118 118),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5231 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6155 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R (R Z6967 u70 70) u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z154,Z3637,Z7128,Z154⟩,⟨Z1075,Z4740,Z1075,Z1075⟩,⟨Z1911,Z5537,Z1911,Z1911⟩,⟨(R Z2880 u40 40),(R (R Z6520 u94 94) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R Z7292 u118 118),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z4931 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5775,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3068,(R Z6721 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4124 u20 20) u84 84),(R Z7682 u110 110),(R u108 Z601 108)⟩,⟨Z1436,(R Z5139 u102 102),Z1436,Z1436⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6000,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6861 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4408,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5253 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6196,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31124 ok31124)
