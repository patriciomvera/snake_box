import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s30504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 111062620389426) (lf 57349)) (node (lf 270363) (lf 119856431841296) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 1116994970223116346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960495) (lf 1098989372571549770) (lf 7449960495) (lf 7449960495))) (node (node (lf 22541666164743) (lf 3441021) (lf 114356457701432) (lf 22541666164743)) (node (lf 1035923583015338118) (lf 10201333784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 16712114389) (lf 1044909887589253128) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361882121) (lf 10939105320) (lf 44531361882121) (lf 44531361882121)) (node (lf 12013838485) (lf 131948911886376) (lf 12013838485) (lf 12013838485)) (node (lf 50033349713947) (lf 860280998322323492) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056863) (lf 8560235083095773691916) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 1135014320964337722) (lf 1677910023) (lf 1677910023)) (node (lf 35738221912093) (lf 954868679756480556) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 134151425392676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3424599) (lf 114361826410556) (lf 1335435)) (node (lf 1269903) (lf 8855139800492854706200) (lf 1269903) (lf 1269903)) (node (lf 5436432453) (lf 9150566950839874437184) (lf 5436432453) (lf 5436432453)) (node (lf 62129722695761) (lf 6051162634893771505672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83572548509828) (lf 819744752043212816) (lf 909834884116725828) (lf 83572548509828)) (node (lf 58827831877675) (lf 1080949679992406044) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056162730178) (lf 860268902083624972) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 8560027917512914272268) (lf 16577650871) (lf 16577650871))) (node (node (lf 936828446616682632) (lf 100066497314860) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 102261024309288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16913219796) (lf 1044940127917113380) (lf 16913219796) (lf 16913219796)) (node (lf 2023647) (lf 7748380189865518874644) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 131948912312364) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 122607492759602) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 9002902910864219226148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 127556905664586) (lf 9463472261)) (node (lf 4362346513) (lf 864774695634173976) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 131956025983066) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 90169080578056) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 1116999919636250640) (lf 1044946171472969802) (lf 1946263563)) (node (lf 59927477723173) (lf 837755299040804892) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916693) (lf 945860934504169484) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 114358605185036) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 136350381572140) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 16912449576) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922144) (lf 1004417077253636134) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050873) (lf 1098959680723943444) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 119859854442586) (lf 12550643867) (lf 12550643867)) (node (lf 140750441922748) (lf 9298276001523035996206) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487820840) (lf 134155384815672) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 111061815083046) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3539313) (lf 7674755359649806499890) (lf 2617368583)) (node (lf 1466531) (lf 9150404799263056248856) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 12818677855) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 115457848393736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973579) (lf 89620667007004) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 9298122869240100470812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650887) (lf 122605479067668) (lf 16577650887) (lf 16577650887)) (node (lf 2072701) (lf 7453367388276404027404) (lf 2072701) (lf 2072701))) (node (node (lf 10268876947) (lf 927848737836482614) (lf 10268876947) (lf 10268876947)) (node (lf 103916399583387) (lf 1135002771930857516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 1826872) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 6272640672762163413028) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 954842291477217296) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 1080963973644025910) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943819) (lf 1098986074036666436) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 97867943788586) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 134152364916786) (lf 155659)) (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 6107553867) (lf 113262583201856) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 1044949469739343952) (lf 16175194343) (lf 16175194343))) (node (node (lf 9739988966106397196292) (lf 3408255) (lf 1099005860212703288) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 1080947480969609240) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026200147) (lf 909801897895477256) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 102265520603176) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443220133) (lf 1135002771930857512) (lf 16443220133) (lf 16443220133)) (node (lf 14698569931) (lf 1004406082002976804) (lf 14698569931) (lf 14698569931)) (node (lf 909407) (lf 1098955282677858316) (lf 909407) (lf 909407))) (node (node (lf 10268893331) (lf 13826023502) (lf 10268893331) (lf 10268893331)) (node (lf 11658900736126696767532) (lf 1116998268757737516) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443580645) (lf 1564780) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 846766893926121508) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 134153036005436) (lf 7158066364012550996100)) (node (lf 1564823) (lf 819738698689347608) (lf 1564823) (lf 1564823)) (node (lf 5033730061) (lf 9298239982621621616704) (lf 5033730061) (lf 5033730061)) (node (lf 13577380161132323242064) (lf 7231754255613330292744) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5033385995) (lf 864780748316999696) (lf 1044942872938086468) (lf 5033385995)) (node (lf 837765199679471754) (lf 864776894657429532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 1004393985764278284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 91268860657676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 105564055535660) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 12885426216) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553096568988) (lf 1098983323445657636) (lf 138553096568988) (lf 138553096568988)) (node (lf 9445859000902036996286) (lf 103364025614356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893321) (lf 113260637192270) (lf 10268893321) (lf 10268893321)) (node (lf 516151) (lf 1135043453861691436) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 107758515421240) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 9002920925262728740900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 127557308317776) (lf 10000375941)) (node (lf 10805813393) (lf 83569326522392) (lf 10805813393) (lf 10805813393)) (node (lf 114912858267791) (lf 136355548954736) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332435) (lf 9002749773083725561864) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946263557) (lf 89620398538776) (lf 1099005860212736104) (lf 1946263557)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 122604942622732) (lf 16443416773) (lf 16443416773)) (node (lf 8255332411) (lf 134149814779916) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 878301994572759086) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1117009263874179112) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 122606687453222) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 7453376399873705295892) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 131954482479200) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 891820484734795844) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 11140956198) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 882808885621522488) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 837753100017549336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434513) (lf 1004384089891045384) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867109) (lf 7674647250169005228040) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301723143) (lf 878301993364799516) (lf 5301723143) (lf 5301723143)) (node (lf 11289920813158002606098) (lf 9150666010240467468316) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711868629) (lf 1004411578487455764) (lf 16711868629) (lf 16711868629)) (node (lf 114852675792889672658419772) (lf 882782500026875916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86321931657349) (lf 1080971125167358006) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010609527555859234970) (lf 927841584031383596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 14966882372) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 7674611236765148987428) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 9664036880) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 8855301948771138011194) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 945864779774967878) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 108863060230186) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 13556596792) (lf 1204357)) (node (lf 778255) (lf 1116971880478933008) (lf 778255) (lf 778255)) (node (lf 99740291233317385788735498) (lf 12885688384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 115461539594322) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740061028098951421956) (lf 107214597963811) (lf 9002893916859104002108) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 9298275989428408090648) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 1004418174752014344) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 8559955859918876213260) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697059469) (lf 113262784528424) (lf 114908697059469) (lf 114908697059469)) (node (lf 134153036513444) (lf 954863182198259752) (lf 134153036513444) (lf 134153036513444)) (node (lf 14698504347) (lf 891817740586237988) (lf 14698504347) (lf 14698504347)) (node (lf 2105583) (lf 7453223277486374420500) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 786476) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 16375513183) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 127556503011396) (lf 2483101701)) (node (lf 1318945) (lf 927825091356852248) (lf 1318945) (lf 1318945)) (node (lf 7315529741) (lf 131955220676686) (lf 7315529741) (lf 7315529741)) (node (lf 141303419314385) (lf 630578721870413832) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 9002920943954426413126) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1116978477548273692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 14966423564) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 765688906225369100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570207763) (lf 116561319460908) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 1080969471201902632) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 114359142055956) (lf 8658067553) (lf 8658067553))) (node (node (lf 720660063086346376) (lf 1117005970372755534) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 864786792409727022) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 111063492804664) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 9003056033251550101540) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 14093746258) (lf 13221666949)) (node (lf 12953329809) (lf 7084333434206809341976) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 8855392031758801862734) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 93467615510536) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 837759151089598488) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416725) (lf 1004393986301149204) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 936825693676175372) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487979) (lf 138546787385384) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 882810541734133802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 909808495837659156) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 702640709391581200) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 9298023804341949300790) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 936856481008582724) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391803) (lf 8560090982201348735014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1098981670956531768) (lf 11208351879)) (node (lf 30239321546759) (lf 7600923333064909127704) (lf 30239321546759) (lf 30239321546759)) (node (lf 62128917192721) (lf 1004393985495842824) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681428) (lf 7453367386077380771848) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 102258474057768) (lf 16308953267) (lf 16308953267)) (node (lf 16644751572) (lf 945837291984273428) (lf 16644751572) (lf 16644751572)) (node (lf 16980599029) (lf 9002902897670079692812) (lf 16980599029) (lf 16980599029))) (node (node (lf 117108257235077) (lf 864793393975787578) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227823600260169882) (lf 1135007169977434156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 13557555274) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 103365099356196) (lf 3457297) (lf 3457297))) (node (node (lf 12684861595) (lf 1080943082922672144) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512300269574) (lf 119859250413626) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 122608834936902) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 11409391658) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 884792) (lf 1204359)) (node (lf 1319055) (lf 6862891440528599253016) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 954868680561950784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 127550597431391) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 684626317392527492) (lf 89619861667856) (lf 9002956967253887303740) (lf 684626317392527492)) (node (lf 57728185999369) (lf 10469310492) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211795902611) (lf 1098953083654234120) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880279) (lf 90169349013516) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817677) (lf 131948912074792) (lf 114909770817677) (lf 114909770817677)) (node (lf 134153036398740) (lf 1135007169977434152) (lf 134153036398740) (lf 134153036398740)) (node (lf 16980336853) (lf 936838888822538276) (lf 16980336853) (lf 16980336853)) (node (lf 2056431) (lf 738671709997269012) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 1597536) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 113256140750892) (lf 12953559197) (lf 12953559197)) (node (lf 7449944167) (lf 1004411580500721714) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 882795694166409252) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 13288439878) (lf 4630618117)) (node (lf 6509830173) (lf 1116976278524985368) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 666607515399782408) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 89619862126608) (lf 8560226109981379395658) (lf 11476885643)) (node (lf 33538124898317) (lf 8855256896282189807644) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416787) (lf 860290892316508172) (lf 16443416787) (lf 16443416787)) (node (lf 17249018101) (lf 9395699724) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013707411) (lf 119859854393388) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 14227767336) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 134150351650836) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 981902379597906006) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 136351119769646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 115461539381304) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 97867675353126) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 16375513196) (lf 1006706695)) (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 1135039055815114848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 103363220307976) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 107212585041944) (lf 85771571798154) (lf 85771571798154)) (node (lf 855780147877691534) (lf 131951865233436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 14966489108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 7231970430594467725324) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981044251920580612) (lf 1080971124630487086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 864786790262095916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 1098983323848310826) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8560235087493820203028) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477269) (lf 79167790317584) (lf 33537319477269) (lf 33537319477269)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1044942872669577284) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 891803992932794406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 107759387836472) (lf 13356032135)) (node (lf 100617059360903) (lf 9298023787849274884120) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 105012487716872) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712114419) (lf 8560199052099731406856) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 116553870049320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751512) (lf 81371108990996) (lf 16644751512) (lf 16644751512)) (node (lf 16980549821) (lf 9002920912068589207564) (lf 16980549821) (lf 16980549821))) (node (node (lf 14295408773) (lf 107214866743354) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311931) (lf 1116994970222805036) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 13959422032) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 114360215797796) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 105562780467216) (lf 10537312397) (lf 10537312397)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630956) (lf 945866978798223434) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162439) (lf 9002956957358282653738) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 114361155321906) (lf 155653)) (node (lf 270359) (lf 9664462864) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 9150666026733141884986) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 22541129293829) (lf 3539325) (lf 115455969345592) (lf 22541129293829)) (node (lf 1035927981061849222) (lf 131951596797976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 891787499385962504) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549861) (lf 9003056017858387312648) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 13086588968) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443138213) (lf 136347495268392) (lf 16443138213) (lf 16443138213)) (node (lf 67626072629275) (lf 12819136548) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007735) (lf 9002956940865608237068) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311917) (lf 981890277923356716) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 15570821224) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 7453286336677250744356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3473751) (lf 115461338054716) (lf 1597579)) (node (lf 1564827) (lf 9150287705672744402968) (lf 1564827) (lf 1564827)) (node (lf 7315529803) (lf 1080969471202164800) (lf 7315529803) (lf 7315529803)) (node (lf 111225898279995991999184976) (lf 6272523563778688778248) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2885787659) (lf 878301992559493136) (lf 9002920942854914785348) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043744303020015894674) (lf 1004384090159480844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 738667311950757900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155233932) (lf 107214597963820) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 1080966172666970152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14631469212) (lf 105014367191076) (lf 14631469212) (lf 14631469212)) (node (lf 2023615) (lf 9002758786880050085908) (lf 2023615) (lf 2023615))) (node (node (lf 10330428900450345598996) (lf 954876383787122766) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564735) (lf 136347495694380) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1099000916571226162) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 7674755351953225105444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 13556875338) (lf 10000343173)) (node (lf 6509830161) (lf 10200907800) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 16107044960) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 7453223270889304653832) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 1098989367538319434) (lf 24740957921293)) (node (lf 59926403915789) (lf 8855274910680699322396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745093) (lf 1004418175020449804) (lf 1745093) (lf 1745093)) (node (lf 8389615731) (lf 115458116829196) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 136352529055788) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 954876376337989672) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450596896) (lf 1004418176765280294) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050865) (lf 846758101054357524) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 7822257256844736544822) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 882808887433527356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 114360350015526) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3178869) (lf 909824988512075826) (lf 4764852231)) (node (lf 1351717) (lf 9297978751853001097240) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 134153237332063) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 107212853051420) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 9150566931048665137180) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 882786897200971796) (lf 14430036119) (lf 14430036119)) (node (lf 68727732084845) (lf 7674728317161321299980) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117108257235091) (lf 963877534855512118) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001394393259) (lf 837769590141796396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 12819333180) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962124) (lf 79171279978512) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125908377182341) (lf 9298239977124063477814) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 1099000917779185732) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 11408965674) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 12616958008) (lf 77978150488493595035746308)) (node (lf 221199) (lf 7822347307946563190800) (lf 221199) (lf 221199)) (node (lf 7181295691) (lf 116561118134336) (lf 7181295691) (lf 7181295691)) (node (lf 16175194319) (lf 114356457824336) (lf 16175194319) (lf 16175194319))) (node (node (lf 9740061023700435124228) (lf 3506559) (lf 134148204101688) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 1116976278525444120) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033483997203) (lf 936823495659749384) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147479) (lf 6936642381429482881036) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728584) (lf 105564055535656) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443220117) (lf 864791188308672552) (lf 16443220117) (lf 16443220117)) (node (lf 16846119123) (lf 882810541331480612) (lf 16846119123) (lf 16846119123)) (node (lf 115457138689183988937637950) (lf 90169885884436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (node (lf 11658900736126696652828) (lf 1135012667535654956) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15638241477) (lf 884831) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 909817289648832548) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3473755) (lf 111063828348996) (lf 1089541)) (node (lf 1826967) (lf 837753097467265048) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 9298276011418640646208) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323209296) (lf 7305541231908302716936) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033517067) (lf 10939924496) (lf 9003056050843736145988) (lf 5033517067)) (node (lf 1053944579064422562) (lf 10469343260) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1744981) (lf 860280996711710732) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515496) (lf 7305658327697637818380) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1543675923) (lf 1335340) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 927847081589604392) (lf 135801968320663) (lf 135801968320663)) (node (lf 16913170588) (lf 1099000915631702052) (lf 16913170588) (lf 16913170588)) (node (lf 2105473) (lf 107762072190996) (lf 2105473) (lf 2105473))) (node (node (lf 10805780629) (lf 113262784675918) (lf 10805780629) (lf 10805780629)) (node (lf 516143) (lf 7822239238048180518958) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 122608700391480) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9002947946860493013028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 13959528528) (lf 11074117765)) (node (lf 12953329821) (lf 1080947480969183256) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 91268592222216) (lf 8255332403) (lf 8255332403))) (node (node (lf 3020136461) (lf 89620398571544) (lf 3020136461) (lf 3020136461)) (node (lf 61026049777679) (lf 864776896805077020) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295802005) (lf 1098983321835044876) (lf 14295802005) (lf 14295802005)) (node (lf 8255135803) (lf 9002812825677532119052) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496403) (lf 878304193596047406) (lf 15944596496403) (lf 15944596496403)) (node (lf 11511056563710617518104) (lf 1135023662652096552) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 876647) (lf 1099000915765919782) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 891794097328144404) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 136352529055840) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 864791190456238134) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 1004411581708681284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 134151559610406) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 945859281344233528) (lf 10134560903)) (node (lf 125355399856260) (lf 8855274908481676066840) (lf 125355399856260) (lf 125355399856260)) (node (lf 7584096337) (lf 860277697908342792) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867093) (lf 882780298319167496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 9298239962830412316700) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430150809) (lf 909808494965243924) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025499227619388) (lf 9002893890470824935436) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537345173) (lf 1116999922186387510) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029098) (lf 954863182198259756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 13289119814) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 8560054952304818077732) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 927820693310373904) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276495052932) (lf 9150449853951027707962) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584194667) (lf 1004418178912763974) (lf 7584194667) (lf 7584194667)) (node (lf 3522881) (lf 111062083518506) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 13959299128) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 702645107438092312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 131954281152576) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 115455969452114) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122371432583) (lf 878285499884830736) (lf 7674755365147364638780) (lf 84122371432583)) (node (lf 31338833158153) (lf 85764860084252) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020455122562727954) (lf 1044909887320743944) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 666609717912698892) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697059465) (lf 119857706909736) (lf 114908697059465) (lf 114908697059465)) (node (lf 134153036513428) (lf 100062001020968) (lf 134153036513428) (lf 134153036513428)) (node (lf 16846119067) (lf 1004411579561197604) (lf 16846119067) (lf 16846119067)) (node (lf 2105567) (lf 7674584206371291693076) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 786467) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 16107044908) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 16376389748) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 7453367401470543560740) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 13154222148) (lf 4630585349)) (node (lf 2214830105) (lf 954846689523728408) (lf 2214830105) (lf 2214830105)) (node (lf 7315431437) (lf 136353267253326) (lf 7315431437) (lf 7315431437)) (node (lf 1153054011731804368) (lf 9002641686692668473352) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 1044943972449714246) (lf 13624254603)) (node (lf 33538124898341) (lf 95667980976156) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 860285394758287372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 7305676342096147333132) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 117658683621420) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220062870) (lf 1116998268757737512) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 122606687027238) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 115458653700116) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 981901280086278228) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 116559910174766) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 111057050353720) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 1098968476817391652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3211631) (lf 134154512400466) (lf 13221798021)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 8781650092566125297862) (lf 981901273442500692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662547) (lf 765686710691774472) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 878307490654584856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 113260167282716) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 765693306889125908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 1044912086343680012) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 954870335063883822) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67624059232299) (lf 1117024657037197352) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 882798991828877354) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 9002920916466635718676) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 7084252365015470014480) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 1004417079266902084) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440955) (lf 936839987327336486) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 909834881834975288) (lf 13355835527)) (node (lf 56628540153895) (lf 864774697781821464) (lf 56628540153895) (lf 56628540153895)) (node (lf 132505178595473) (lf 860280996443275272) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316500) (lf 882780301003620360) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892722831) (lf 927848736091652124) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 105557411594280) (lf 12550824083) (lf 12550824083)) (node (lf 14363033752) (lf 1004418175557320724) (lf 14363033752) (lf 14363033752)) (node (lf 16980598973) (lf 7674755338759085572108) (lf 16980598973) (lf 16980598973))) (node (node (lf 14295441557) (lf 13087752250) (lf 14295441557) (lf 14295441557)) (node (lf 1548349) (lf 864793387331960876) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 14966931530) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 107763145932836) (lf 3490065) (lf 3490065))) (node (node (lf 10805813397) (lf 1116971880478507024) (lf 10805813397) (lf 10805813397)) (node (lf 12027736546106338197510) (lf 12483035194) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 1098987173548294214) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 134151828045866) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 16375513144) (lf 1335431)) (node (lf 1564833) (lf 7084252369413516525592) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 9150539929242110165056) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 134153237332076) (lf 1974385) (lf 1974385))) (node (node (lf 79174032212100) (lf 107212047712272) (lf 7453376426261984362564) (lf 79174032212100)) (node (lf 1400875) (lf 927827290380107804) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 1098983321566609416) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 7231862344203410636812) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817673) (lf 131954482479144) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 864793387331960872) (lf 1499191) (lf 1499191)) (node (lf 14698586269) (lf 945860936114782244) (lf 14698586269) (lf 14698586269)) (node (lf 2056415) (lf 9002749779680795328532) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 16107462768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 1080977167783411756) (lf 16980123837) (lf 16980123837)) (node (lf 7986815079) (lf 936846585403932722) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 9002893903664964468772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 134153707094086) (lf 2483200005)) (node (lf 2214797329) (lf 1134990677302902808) (lf 2214797329) (lf 2214797329)) (node (lf 44535523139655) (lf 138552693194836) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 666607518889443336) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 107212048171024) (lf 936859780415881290) (lf 13624369291)) (node (lf 59927477723179) (lf 9297978754052024352796) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295916693) (lf 882810539720867852) (lf 14295916693) (lf 14295916693)) (node (lf 16712114409) (lf 103363488743436) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161191059) (lf 10939531308) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 786472) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 909818390569893926) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 882786895388934164) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107389979) (lf 117660831187030) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 9298113871936450363438) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 122609640030264) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506479) (lf 11140530214) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 945853783786061874) (lf 1543577607)) (node (lf 1351843) (lf 7600878297068635340824) (lf 1351843) (lf 1351843)) (node (lf 8781650092016033906830) (lf 1135043453861691488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 107761266884616) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771370446980) (lf 1116999920173121560) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 136349911810076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 801722103908155412) (lf 14430134471) (lf 14430134471)) (node (lf 16846250171) (lf 7453331359479384997900) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046450943836164) (lf 837769597188259894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 11677319212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 12819251250) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 1044916484659019796) (lf 3326211) (lf 3326211))) (node (node (lf 33537050976269) (lf 819734300642836496) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 107764958199876) (lf 7315742795) (lf 7315742795)) (node (lf 3277117) (lf 8560226090190170095654) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 1098986069003108408) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 113259898847256) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955422773392) (lf 1004406080123928584) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980549875) (lf 909801898767892488) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 107212853477404) (lf 13892706439) (lf 13892706439)) (node (lf 12685041829) (lf 117653515894824) (lf 12685041829) (lf 12685041829)) (node (lf 16644735128) (lf 122605479493652) (lf 16644735128) (lf 16644735128)) (node (lf 1153060609606975676) (lf 8560226075896518934540) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7822122132367603810436) (lf 1080966176089964602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064438813) (lf 1135009369000722476) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 14966980688) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 115459727441956) (lf 3277077) (lf 3277077))) (node (node (lf 12684861589) (lf 864770299735310352) (lf 12684861589) (lf 12684861589)) (node (lf 118211393151111) (lf 9298122885732774887482) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 1044946171204460618) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 1044928579286925354) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 115460666966066) (lf 90119)) (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 9298239979323086733370) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 945870277333106768) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 22541666230281) (lf 3359103) (lf 1098993765584617528) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 136349643374616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 1004411577682149384) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549845) (lf 1098953083654602760) (lf 16980549845) (lf 16980549845))) (node (node (lf 82209907356971112272592904) (lf 100066497314856) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443138197) (lf 138546786959400) (lf 16443138197) (lf 16443138197)) (node (lf 12765696389844703002650) (lf 14966620196) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007727) (lf 1044912086612508684) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 105564055797824) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 105559559241772) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 15570108511) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 7748434241857140441124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3490135) (lf 127555966140476) (lf 1335443)) (node (lf 1826971) (lf 9297861658262689251352) (lf 1826971) (lf 1826971)) (node (lf 5436432397) (lf 1116998268757999680) (lf 5436432397) (lf 5436432397)) (node (lf 13577380161132323242088) (lf 76974940848136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 837759150552727568) (lf 936856481880997956) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 1134992876326158364) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929188018558074372242) (lf 860277698176778252) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155233928) (lf 102265520603180) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617327796375) (lf 1116994970222805032) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553096568988) (lf 90167202013220) (lf 138553096568988) (lf 138553096568988)) (node (lf 1958111) (lf 93468420816916) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598984) (lf 963883583041880142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 138546787385388) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 105015977410616) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 8560199067492894195748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 134153975529546) (lf 11074084997)) (node (lf 6510092321) (lf 927825091356885016) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 16643981408) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896979) (lf 7748371176069194350600) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946296333) (lf 1135014318145765392) (lf 1044950569519480914) (lf 1946296333)) (node (lf 59927477723149) (lf 9150422815860589019164) (lf 59927477723149) (lf 59927477723149)) (node (lf 2007253) (lf 105012756578316) (lf 2007253) (lf 2007253)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 138549404860460) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 113256140750888) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450596896) (lf 1044926379995160614) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050817) (lf 9002857866071852417044) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 909830485197799484) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 115459861659686) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764917767) (lf 3228021) (lf 8560226096787239862322) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 7084387477402337886232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 1004379691844468744) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867123) (lf 9127690248) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 5301739535) (lf 5301739535)) (node (lf 11289668611578869858322) (lf 1080949679992864796) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164807) (lf 1004410478975811604) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 7748515293456293724172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 981891933365026870) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 864791188308672556) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 13154902084) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 10478020865789331144716) (lf 1080943082922639376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125358554259650) (lf 105565599039546) (lf 125358554259650) (lf 125358554259650)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 103365502009386) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 13153894456) (lf 1106053)) (node (lf 188431) (lf 954842292282884112) (lf 188431) (lf 188431)) (node (lf 7181393995) (lf 117660629778496) (lf 7181393995) (lf 7181393995)) (node (lf 16175194287) (lf 1099000918584492112) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740061028098481635332) (lf 3539327) (lf 7453367414664683094076) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 1134990677303361560) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 945860934235734024) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389081661512712200) (lf 1335336) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16443023509) (lf 12214255656) (lf 16443023509) (lf 16443023509)) (node (lf 14698569883) (lf 882795693293994020) (lf 14698569883) (lf 14698569883)) (node (lf 2105595) (lf 7231862348601457147924) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 12953559227) (lf 13825065004) (lf 12953559227) (lf 12953559227)) (node (lf 15638241445) (lf 1826924) (lf 15638241445) (lf 15638241445)) (node (lf 3490077) (lf 1044925280483213348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3490139) (lf 114362363281476) (lf 872488965)) (node (lf 1564815) (lf 864774695634141208) (lf 1564815) (lf 1564815)) (node (lf 7315529797) (lf 116562057658446) (lf 7315529797) (lf 7315529797)) (node (lf 13577380161132188991568) (lf 7453115184498247565320) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9597722763) (lf 13087408144) (lf 1098986069003436100) (lf 9597722763)) (node (lf 1053937981793255562) (lf 954848888547016732) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158341) (lf 12818939916) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 93467883945996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1812111379) (lf 1597484) (lf 1812111379) (lf 1812111379)) (node (lf 855784546461073558) (lf 954868679756480552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 12819152934) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 108861583835156) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268876937) (lf 1080977171206242382) (lf 10268876937) (lf 10268876937)) (node (lf 1581247) (lf 7822257252446690033710) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 108864469516344) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 9002956954059747770404) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 134154378182736) (lf 13221601413)) (node (lf 10805780625) (lf 1116976278525018136) (lf 10805780625) (lf 10805780625)) (node (lf 113813078204559) (lf 138555109113976) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 747672312182259720) (lf 7718199347) (lf 7718199347))) (node (node (lf 80999653353768227677749252) (lf 107212584615960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594852390) (lf 8855301932278463594524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443416725) (lf 1099000914021089292) (lf 16443416725) (lf 16443416725)) (node (lf 16980599027) (lf 882782497342423052) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074131) (lf 11678277678) (lf 46730922074131) (lf 46730922074131)) (node (lf 11511308765289750265880) (lf 131948912312360) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 942183) (lf 12819185706) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1117024662070427760) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 8855301946572114755638) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 909834883244310596) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277113) (lf 801731996895559718) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 1044938474622779448) (lf 11208302727)) (node (lf 1368103) (lf 9297996766251510611992) (lf 1368103) (lf 1368103)) (node (lf 6510223377) (lf 1004392885984198664) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582389332) (lf 74774038904840) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 878304192388087836) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 9298275991627431346204) (lf 12550856883) (lf 12550856883)) (node (lf 16711868569) (lf 936830092729516052) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227553852) (lf 8560181039900245147660) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 117108525703317) (lf 1135007172595253302) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150620029082) (lf 100062001020972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 13288333382) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 97867541135396) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 954842291477250064) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276495052932) (lf 9298023806540972556346) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389501035) (lf 1044943972181205062) (lf 8389501035) (lf 8389501035)) (node (lf 3547567) (lf 114360618450986) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 14093533240) (lf 1597573)) (node (lf 1319067) (lf 702645107706527768) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 136352327729216) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 122609640243282) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122371432581) (lf 734172510832263184) (lf 909830486070214716) (lf 84122371432581)) (node (lf 57728185999397) (lf 837755296490520604) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222074355730) (lf 105012488142856) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 9002677717688710758412) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 10939531304) (lf 88520417976457) (lf 88520417976457)) (node (lf 134152365310100) (lf 1080963973643681832) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003407855819) (lf 909832139095752740) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 7748371182666264117268) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1335392) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 16643981356) (lf 16980091067) (lf 16980091067)) (node (lf 1099005867796758692) (lf 1004406082942500914) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3440927) (lf 7748515306650433257508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 134153572876356) (lf 1409392645)) (node (lf 2214830097) (lf 83569326489624) (lf 2214830097) (lf 2214830097)) (node (lf 1495254455284219972) (lf 14227865684) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 140753663541480) (lf 6051198663690790535176) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 1098987168515063878) (lf 11476787339)) (node (lf 24741897609229) (lf 783712103512260636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 1004400582834143244) (lf 1745107) (lf 1745107)) (node (lf 16712130793) (lf 8560054939110678544396) (lf 16712130793) (lf 16712130793))) (node (node (lf 10134659219) (lf 117660831105068) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1135012667535654952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 882796792805621798) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 127553281785876) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959660571) (lf 116561319559252) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 11677728814) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 114362027737144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 93469628776486) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 15570141288) (lf 7231862348606289805445)) (node (lf 319523) (lf 9297942723055982067736) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 1080980466318442580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 97865662087176) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 10939990040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971407) (lf 119857237147676) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 12819005460) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 76973062160396) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 963877534318641198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 1135039055815114792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 93465736896554) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 936830093601931284) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025429) (lf 85771570872336) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630403) (lf 12214599734) (lf 1630403) (lf 1630403)) (node (lf 136355549880548) (lf 1004418178778546244) (lf 136355549880548) (lf 136355549880548)) (node (lf 3473723) (lf 7748515307749944885286) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 936856480001851448) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 8855301930079440338968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16107839694) (lf 12818907144) (lf 16107839694) (lf 16107839694)) (node (lf 13724936101522781798484) (lf 891787500258377736) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 954870333855924252) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 360488) (lf 16308986035) (lf 16308986035)) (node (lf 136353804877976) (lf 1044916484390510612) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249050869) (lf 8560199054298754662412) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026797) (lf 12482723884) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 13959299135) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 108862657576996) (lf 3522833) (lf 3522833))) (node (node (lf 103914654638221) (lf 95667175669776) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504384708614) (lf 131953878499386) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194605) (lf 1099000917913403462) (lf 7584194605) (lf 7584194605)) (node (lf 3293509) (lf 882798990016839722) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 107764756545596) (lf 1597575)) (node (lf 1826977) (lf 85772107743256) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 9298113881832055013440) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 134155384815724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83572078723204) (lf 89619861700624) (lf 7674755369545411149892) (lf 83572078723204)) (node (lf 32438747504683) (lf 954848888546983964) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 1098953083654496264) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 7305649320498383061004) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 138549404860456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 12482723880) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336797) (lf 945846088077295652) (lf 16980336797) (lf 16980336797)) (node (lf 2056383) (lf 91269397528596) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 116554675683372) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1004417078058942514) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 7453376408669798318116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 114362765934666) (lf 4630683653)) (node (lf 4362346521) (lf 819738698689380376) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 14362083414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663492304) (lf 9002677715489687502856) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 9002947967751213940810) (lf 13624500363)) (node (lf 59926403964941) (lf 7084387479601361141788) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916741) (lf 1004411577950584844) (lf 14295916741) (lf 14295916741)) (node (lf 17249018089) (lf 107761535320076) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013723795) (lf 13087014956) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 16107044904) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585337444088922192) (lf 1004413778718703654) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 8657969217) (lf 945837291111645204) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 1080959575597514798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 127556167467064) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 103365233573926) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1044932977064607794) (lf 2617319431)) (node (lf 1368227) (lf 819738701508034584) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 9298276037806919712880) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 111059801817096) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798148) (lf 89620666974236) (lf 85771571798148) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 105013293023252) (lf 16577650899) (lf 16577650899)) (node (lf 16846119099) (lf 846753703007846412) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046451145187332) (lf 878307492667850806) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 103916399648939) (lf 954858784151683116) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 14966734898) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9003056024455457079316) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 9664004112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 6778691653) (lf 9150539923744552026166) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 107759388057668) (lf 7315742763) (lf 7315742763)) (node (lf 3326269) (lf 9002956955159259398182) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1122313) (lf 3391869) (lf 111057922768952) (lf 1122313)) (node (lf 819750800901554310) (lf 116558433779736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131955422773392) (lf 882780300131205128) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980582645) (lf 9002920909869565952008) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 12685041813) (lf 119852807585832) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 1099000914557960212) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 936825695555420172) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1080971125435793466) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 12885426220) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 14094426194) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 127554355527716) (lf 3293461) (lf 3293461))) (node (node (lf 12684861581) (lf 113259361976336) (lf 12684861581) (lf 12684861581)) (node (lf 1035945575865442498) (lf 9150566947541339553850) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 111063493083210) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 11945836594) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 127555295051826) (lf 155655)) (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 9298276008120105762874) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1004418179583852624) (lf 16175194347) (lf 16175194347))) (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 127550597431352) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834460741651) (lf 909832137216704520) (lf 47834460741651) (lf 47834460741651)) (node (lf 9298276040563618513108) (lf 6051198665889813790732) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035389073414974177288) (lf 107214597963816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12684927125) (lf 11677319208) (lf 12684927125) (lf 12684927125)) (node (lf 12765696389844702937114) (lf 105014366765092) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974959) (lf 9003056020057410568204) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 1080969471201902636) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 15571083368) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 801730900873592868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3359067) (lf 12617351228) (lf 1597587)) (node (lf 1237135) (lf 83565836828696) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 9150666030031676768320) (lf 7315480645) (lf 7315480645)) (node (lf 13577312605488510992464) (lf 630578718380752904) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885804043) (lf 878304191582781456) (lf 8560235113882099269700) (lf 2885804043)) (node (lf 102816082649227) (lf 819740897712635932) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 1004392886252634124) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440295481) (lf 6272640659568023879692) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 936836693155217544) (lf 107214866432044) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 16913219740) (lf 122606553235492) (lf 16913219740) (lf 16913219740)) (node (lf 1958079) (lf 9932570644) (lf 1958079) (lf 1958079))) (node (node (lf 10268893333) (lf 981897981551394894) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 1117024657037197356) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 107764957872184) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 909817291930681380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 115462680232016) (lf 13221568645)) (node (lf 10805813401) (lf 963853888912719896) (lf 10805813401) (lf 10805813401)) (node (lf 131405666967751) (lf 16912449632) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896947) (lf 738665112927502344) (lf 7986896947) (lf 7986896947))) (node (node (lf 3020038157) (lf 878287699444989976) (lf 9003056058540317540434) (lf 3020038157)) (node (lf 11068532865973856059404) (lf 9297996768450533867548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1745045) (lf 76973062479884) (lf 1745045) (lf 1745045)) (node (lf 8389615675) (lf 9396125708) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 138551552344108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 116554675683368) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 91266713640998) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 8560172037099036901396) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 131952334995552) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 7600923349557583544374) (lf 140750441922720) (lf 140750441922720)) (node (lf 136905372803303) (lf 1004418178241675324) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359031) (lf 127554489745446) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 8560235103986494619698) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 102264782405656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412305) (lf 666607518017028104) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306159701) (lf 134149546344456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 819744752848519196) (lf 5301723147) (lf 5301723147)) (node (lf 11289920815357227327522) (lf 1116978477548699676) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798001593970114710) (lf 891794096455729172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 8560172032700990390284) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408787) (lf 107214598307894) (lf 14295408787) (lf 14295408787)) (node (lf 138001260109995) (lf 12214255660) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 13154115652) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 7305676355290286866468) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799912972) (lf 864770297587662864) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 116561454579844) (lf 864793389479493690) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 936857580520210502) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 107763548586026) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 13288128568) (lf 1138821)) (node (lf 516119) (lf 8855391997673941401616) (lf 516119) (lf 516119)) (node (lf 6107521035) (lf 119859653066816) (lf 6107521035) (lf 6107521035)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740061028098951421958) (lf 107212852977692) (lf 882808888305942588) (lf 9740061028098951421958)) (node (lf 57728185999399) (lf 9298239960631389061144) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 945830694914506760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 1597480) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366039732372) (lf 927841584031383592) (lf 103366039732372) (lf 103366039732372)) (node (lf 16846119115) (lf 1004410480049553444) (lf 16846119115) (lf 16846119115)) (node (lf 2105591) (lf 7305649324896429572116) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 14362894422) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 14227767340) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 16376127604) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 90167201693732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 115461874925636) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 10200875032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383245) (lf 13825212494) (lf 5436383245) (lf 5436383245)) (node (lf 132507192074449) (lf 8559919828922833928200) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403029131) (lf 927831143100301328) (lf 7748542346939895201862) (lf 10403029131)) (node (lf 1053944578863022218) (lf 85768349777948) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 9396019212) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 6567806579146423091212) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422724115) (lf 113262784528428) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 105559559241768) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 111060607123476) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805780617) (lf 1080977173353726030) (lf 10805780617) (lf 10805780617)) (node (lf 1564859) (lf 105564793733166) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 122608834625592) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 1044925280752042020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 127557442535506) (lf 11074183301)) (node (lf 12953329817) (lf 1134990677302935576) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717199) (lf 954876377143345230) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 9002758780282980319240) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 878301993096364056) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 9150449837458353291292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443416773) (lf 747678908379611156) (lf 16443416773) (lf 16443416773)) (node (lf 16980599019) (lf 909804095509299212) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496389) (lf 13087653934) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 136347495694376) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 105014769418282) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 7674755343157132083220) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 83572547584016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 9150449851752004452406) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 936856487451033668) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359035) (lf 7674647266661679644710) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 103361341259832) (lf 13355786375)) (node (lf 30239724216359) (lf 105563317338136) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 747672311309844488) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681444) (lf 1098953083654176776) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 100059182366760) (lf 12282388627) (lf 12282388627)) (node (lf 16711852185) (lf 1004417076045676564) (lf 16711852185) (lf 16711852185)) (node (lf 14020102025498824900668) (lf 891789699281633292) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10268876933) (lf 1135014320695902262) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 1116992771199516716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1597603) (lf 14966898758) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 11006312484) (lf 3375377) (lf 3375377))) (node (node (lf 10537361549) (lf 79171280011280) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504854511682) (lf 116560715481146) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478765) (lf 108858899685446) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178821) (lf 127554758180906) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3195219) (lf 15570108472) (lf 1138823)) (node (lf 1319063) (lf 6420169582758764707864) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 138551351017536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415))) (node (node (lf 684626317392527492) (lf 878287698908119056) (lf 8560235109484052758588) (lf 684626317392527492)) (node (lf 57727112224777) (lf 864776894657396764) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 74774039224328) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 6125057699778824273932) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697043081) (lf 131952334995496) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675118133396) (lf 1116992771199516712) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956382669815962) (lf 909817291058266148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 786499) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 16912449580) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 8560172045895129923620) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 114362497499206) (lf 2483134469)) (node (lf 4362346525) (lf 1080947480969150488) (lf 4362346525) (lf 4362346525)) (node (lf 1495239061718728716) (lf 131955623329876) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 132507124957392) (lf 81372987424776) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624270987) (lf 981891930814890000) (lf 7748569370736682729546) (lf 13624270987)) (node (lf 59926403964965) (lf 9297942725255005323292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916741) (lf 105012756152332) (lf 14295916741) (lf 14295916741)) (node (lf 141303956283625) (lf 9002776796880513089548) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10403094675) (lf 119857706909740) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 13825065000) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 9932996628) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107144219) (lf 1080980471888609364) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 131953073193006) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 114355585286200) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 6936741474914936373286) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3375473) (lf 134155988795496) (lf 1105927)) (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 1117024657037197408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 9127264264) (lf 16577880275) (lf 16577880275))) (node (node (lf 79174300680324) (lf 13087473688) (lf 79174300680324) (lf 79174300680324)) (node (lf 131403384938639) (lf 10469769244) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 9932890132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046451145187346) (lf 981891932828155950) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 94902964506261946789871642) (lf 837765192095219756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 122606955888682) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 9002947938064399990804) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 9150287701274697891856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044942878508122180) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 9002893904764476096550) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 945863679390810168) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 9150449835259330035736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027440272) (lf 14966390792) (lf 14027440272) (lf 14027440272)) (node (lf 13724936103172250566740) (lf 9002902895471056437256) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 113254932512808) (lf 102816619585683) (lf 102816619585683)) (node (lf 136353804877976) (lf 81371108728852) (lf 136353804877976) (lf 136353804877976)) (node (lf 17249050813) (lf 909804097791148044) (lf 17249050813) (lf 17249050813))) (node (node (lf 14295474325) (lf 927848738104918074) (lf 14295474325) (lf 14295474325)) (node (lf 35738222026781) (lf 954865381221548076) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 13960208464) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 111061680865316) (lf 3178773) (lf 3178773))) (node (node (lf 10805813389) (lf 102264245534736) (lf 10805813389) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389500973) (lf 936859779543466058) (lf 8389500973) (lf 8389500973)) (node (lf 3342661) (lf 891806191956049962) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 108864268189756) (lf 1204363)) (node (lf 1269911) (lf 702645111196188696) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 981890278326222912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 5460866824533992112136) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83572548509830) (lf 107212047745040) (lf 7748542345840383574084) (lf 83572548509830)) (node (lf 32438613270539) (lf 85768349745180) (lf 32438613270539) (lf 32438613270539)) (node (lf 133605092909203) (lf 1099000913752653832) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 7453223273088327909388) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674566190327676371080) (lf 107214061027372) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 954865381221548072) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980287645) (lf 1004418176631062564) (lf 16980287645) (lf 16980287645)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 16644595832) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 1080980466318344236) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 1004418177570586674) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 891802893421166628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 115462277578826) (lf 4630814725)) (node (lf 6509830169) (lf 837753097467297816) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 14630518874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 6272631650169745866760) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 9002956974950468698186) (lf 1155085)) (node (lf 33538124849165) (lf 102265050841116) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416787) (lf 909832137485139980) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284712) (lf 111060070252556) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 131954482479148) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 16643981352) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401457250336) (lf 936839988334166054) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 8657838145) (lf 81371108671508) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361547) (lf 1135024766928781398) (lf 10537361547) (lf 10537361547)) (node (lf 106115624304800) (lf 9298239972726016966702) (lf 106115624304800) (lf 106115624304800)) (node (lf 66528037642281) (lf 7248535608) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 107763280150566) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 7674737345251296985138) (lf 4764803079)) (node (lf 1400995) (lf 8855256894083166552088) (lf 1400995) (lf 1400995)) (node (lf 6510223439) (lf 107764958093380) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 114358336749576) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 107212853018652) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9150512887853136592924) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 81370236256276) (lf 14430134423) (lf 14430134423)) (node (lf 9298289549712696230074) (lf 9002857861673805905932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916399648923) (lf 95663954444332) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 1564728) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 1098959680724369428) (lf 3482023) (lf 3482023))) (node (node (lf 10477894764999764770828) (lf 927820693310341136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5704818693) (lf 9298113876334496874550) (lf 5704818693) (lf 5704818693)) (node (lf 7181262891) (lf 122608700719172) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1044926380263669798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 1044949469739221048) (lf 22541129293831)) (node (lf 1035927981531652258) (lf 119856968712216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16107839632) (lf 1004410478170505224) (lf 16107839632) (lf 16107839632)) (node (lf 16712114405) (lf 9002947931467330224136) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 1187857) (lf 1187857)) (node (lf 16443220147) (lf 6442811432) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 1004393987374891044) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 9002947933666353479692) (lf 1056879) (lf 1056879))) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 927847081589604396) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 11006738468) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 116557896908816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 1080966172667281466) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 111057922941002) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 107764085456946) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p30504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47be07c80f500510f861e583e0a3db00542ac80dca3d7158400e8280a3d30ec434b818d066146b6297873f0a813f561bb91c49e433c847ea8a2f06722c327eac34323593c865378bc5067a2ca2252c3d909493c7e78f8f2109663f5278fc4b1095a3c7a8f3c381238947961d980f12231478e12d8045237a47862a980dca3bf096c2d49175001a0a0a8eec23706ee476e0da81e0a14f12cc25890a6a3b3072c076822ea3af1cdc29991d30906209c414888710fe20c440f85410406135a8eac737161608e441e81e10f1f1fb43c751c5848a47128e9c1bb0d96120c28251d1849a06c28e7c6d306d51516297854487d7011c1f551cd8a7213c28e5c5a90ba1472630486070ae146361d8818d0659426641a886f90e221ba585c52f0472150252bca57161628b419d8a2896170d1c1a08b0a94af0d2419f834514ad42462d485cc9fbb109c2198ef89faf164c8c64a77879600f40ac918f07c1129632f84a4947329dc51c4f239e463f742578fd6a0a733f470b84af1bc53d167a29099095e424279cd0351e7212bc82944a5828a12928e3ca85010a281a8e2c52f0e7e15048ab83ba979f158400e828286db0ebc1b64b33842a087c0d84a7794ee0d0c19c8b1694ef2ccc19e8bce94c3087411581b087db014c1f64a3994c228e419b8a76a38704ec25351c1a37246f28dfc53909e946f60368282a37714dc29c84a0a37316c42d6872885d3096417451b7848e06c28dac2c51d3146ce1ec813b094946c6369836ca29f1d0c8a751af87b212928d6ca59066e29ba8d5c59d00be1714046884d909a1da64178768a353010c0d6809ca34f0ccc0c68195013946961ea85a70801200e12e85a904fd0f0e1d6824f07360f0a3dac8030f69468e07182d086df0ebc1b751a1875e1b4c1b7519f8bd202f415742df87660b7a8cec3ad04960efa8cdcead1d760aec76351998af217128cbc2db0c2b18543088570a32b15e41f047f5905e1fd28c9c131007612c4891911d02b11df6417877ca3230d24339518f8fee1dfe3ef877ea31b014c06e50a58b6642928c5c5ff0756038c167518981e2048a8c3c39d230b1d141e251838bfe17cc31451818e660ee22a1c52f0e7611c42a1517f84a20f12151c5810bba095c051912d05461ebc3ce517d8f7e1dda8bdc6cd0e821ca23dfc8770f7d049e2fa85f11749048609382190241047e079811ea2f30514254432187520c828bbc7650fe145d62c680dca2a70e948a951738b1a45c602580dca2df02cc20c515d874a1cec8aa915d0fc245b644387b4a2d714bc2a181df22d320cc8b3c87f0f0d1b3636786cd0ae1459612880f1024909ae7bc8fc30512397a06ec25b04d5036606c800f01b90a0612e8280a1db02cc20d50a584ba43b281ed04b084e40f21e3c3ad0e920f1a77ecefd214a3b8c84e4efda2ca10a42138efca2cb42ec2198ef2a2c70eb41e35161836e141a771c42b084e3b8a8afc5ff0c5545762ff826f05a1115e29d80fd08ad456e059841ca2b314bc12291530a86455e3f48839907620e28aac3a9066e454e12283bca22b012488a8028a2a30ebc36d914f8c0e1ca28a6c537075e1b7439443e980a20fa28a5c0f104a204728a4c4b3025e056a8a3c57b04cd45162d0806707e9450e04591418f3e1d9643c8764a27f045c04d513d8c1a18e289dc253058209a289cc1d10a5144de129879d04cd44d63698728a2670a5c13251318e9e1fba897c5590aa61002896c253006e0b0c134486d86c208ba428c86d10a144ae08a80d2a2531b9c33a47578eae219c33a51278d4206641985125896204c40ad51238b0a09a2890c239042615043c888871061447e1e886410262124a88ec7a30ef721543bd46b18d621adc3944873830a1a2c0d286af0f0620ec439511b8c1618e288cc60d05bd028605880d2813f0284006809ea22f1ad435e87288c7b0f5c88b46378c6e1c4431e51178bd202f420d5115826e04d411751138f7e21dc43151098b8a1ea688487a888af185c22b511187660b72887c53b0c2e116a886c18d03611eb629d84568ebb1d743d647ff905e1ffa401c88710ad1fe643b88028e9f1d3c3fc510b8ff2442643b88469017217440544d387a6134a3d7c8770f5d20163fd8804a20f063c11748198eae2062424c59d07e51d4e3a988488f831d5c3e047fb8ea61fea882c3d309960f9a269c58f09a5440e1e9858b07d1134e26983ea85b30ecc16c478b8f6621743c55101899643fe1e983eaa1f343e474d858b1d4143f643b87a8a1f70f4c1f450f98b1a164c77350f7821a43d641b877190ba1dc20cbc193032e00a2879c195032200a2878c18b031200a21e2c3ad078943be071810aa1db01e414150eb871e092c1e247618f9e221c43d43bb874a0eea3afc5ff08d61cec29880e30486150c41888370ec21d7c413877110b6141c084842b0c5143a60618102a1cf3ab41618ff0a1cb3a647bf82bd1ec9438e1618ec8a1c31c4c38883d507ae116a839d0e120fa10cc83950e1885610a483c50df87ae0f4c86f9095211b10cc84650df885610a4847426584a60992836d06d0c4241ba86ed0d921b7310c2368a04a1b311ac2308c2ea1af1c5438990d580e201d411750d3809a0fb2868d0d121a600b40188e86a1a7434471a80371c3d4346017803500763882867c2c505763ab2866c2bb05823d92865c2450771) (ReplayFast.packedGroup 6 0x4a5636e8516a52706d411c883322ce03140f15291849a0472947c18d06614a36071928b877649bc084528981de0492441d27310c218a23c9d1670f251e3e376878f11054a1e0dd86cb06b54a161448102a5070634199528180da0a0293fc2b71f6949f639885f724f748cc2a252798b520a0293bc5b3080549d63628506a49f493c314524d8d8e43bc2ff829d0c5b215c8b687cf249a0b3a313c62d0dfe189a939c23724e31cf41dd526f8ee61fa2936c0f1222149ae39f83baa2d345a40f1526981e2490a933c73f077649968ab8544a4c716242e8526190b618aa92fc1b503c54976020925b8166036a92cc42d1d79495e0f19255a2d21512929c6fd077521863f58860a4a30d0c1db524fa48e15123c1c7830fd14936105835aa497489404d524981be042a923c83910bd4916407876ea487183488852418c2e444291fc5a70ba148f62c583e48eeb042c3ba862aa47720643f952398d8a141291bc8351042135a91ad21d24671bb4918c855106548be2a190f5021548b61488f7ca4571fa441c91aca4531d6c41852278496458a87bc24308da031c87b8544a44b01a4035822ea4471d643cc5221849e458a90fc213108547ce08486290eeb1dd443051d98c1611628ebc017012d474e2c191fca383182c31951b58e624872795c4ad1e55469e71a84b11c91468e7128e65057a39428cbcec520aa0af47f7519590b618a28c9c60d05b5460e1ad87d98fb220f28c0c7cf06b145ae05f8120a2c31bac2be86ec8f0f08e43c351378b0644da16bc3b305ad4486297912085bb097416e51598d16475a8aac3b1234d453e1d99196a29309748e05147847245aa891c25d23e5150639b8540a1df1cbc8c150e98b0a44a2865c3a522b13b8e11a90e8947314dc8ec488d8a62474a445c03323291b3e367914e91130b048da48878756468a442ca57147121fe1d2918090fb094c8c942a385860a8a43cc74b0c7121de298916090930f3442448718076448a433c253228d217639f91549077108c771482f807a4522172c25905c90ef61d283bc859f0eac16742a584ae0a92208c3cf082120b612090ee87df0f341f743f5879a0fd2191c3a9064509de12a827684eb095413a42d187560b42166c3ab0599099e129826684d3094c13442eb84b20baa173c25905cd1fb61d290ca87730e941dc43b7874a0eda248c3d109210fc61e683f087e70f341f943f7879a0fda246c3d1091912561e88494891f0f4424745078a62141a21ec53508791e563f687948fd71fb43f547d98fda1f623e5c7ed0f951ef63f687bc8eeb1fb43ba42139076084a3c6c83b0f191f7e41d882c8ee720ec3b9478390761e0a005c7df00151f763ef87dc8f4f1f7c3d3476b8fbe1daa3e2c7df0f891d6641787588edb20bc3b6481b905e206a42dc85d10b5204e42e88128f7321743dc47b390ba1eca410c8711041215643f887c905321fc414480990fe20223e8c87f0fa1210644388408eb7221c3ad4827910e209a407c887101d1f3e44387ce8f8f221c3e3485390aa219a3edc8550fb51f3642a87cc8c0b21e4302479b90ee1e6a3a6c8770e99205643b88148e172234385484591121c2a421c88b0e152106442870a8c0b214c30245519086154241fc8410aa11e6e41f85508f3321142a842138f32084a3cbc79704251e563cd82128f231e54109475b8f22084a005c75b00151d663ac800a8eab1d5400547518ea2002a3a6c74d00150d5e1d3835686b30e9c1ac435b874e0d6a282c5310a09135e29984d689b314cc26c443f8a6a10fa249c3d10925487629785408a7b14bc29e453f8a5e14fa8d6c2452359473e1d791ce87d70f4c1f551bd84ba46f2869c3d321a50fb61e983eca3630ebc8d851c387b2470a2a1c2430a85454e39f9152a43709448c4516f87ae45ba8bcc65f22f1456e1eb915aa25b1604896512f80de44ba876c3d721d945161e6914487d30f4c1f45119876644628ddc04d21f544062c59100a20b014488242db87660b6a170c3b305c1116e29d845a8553097c15442ad84be0ab2155c25f05550f9e1e983e687cb0f4c1f2441f87ae107a20cc3d70831105e1eb841688ab14ec22a44538a76114a22cc53b08b10cbe1d8832e86670ec4199433587620cd2250c3d909410dc61d7837086d70ebc1b54369875e0da2141c25d050509fe12e827e850b097414242af84be0aba254c3d90951128e1ec84a284fb097413e440387aa100a273c53909cd0cb61d8832c86630ec419850eb875e43aa17cc26105f10ac612f82b088030f5420043fd87aa0ff21ffc3d507fd106e1eb841a883b0f5c20e44a787b2129a1e0c3ad07810efe1d683be8a2f14dc28b440587aa10128cfc3d923752f3e12f919e8adf15bc5e751878496461a893c3b1224d4866026910289a701442695217824a01c414047878a5e1504419887f0f0e0e9c0da912103c6037c05f811ca42b068c909c8350f0321c43c05211853a3d9216ec27d050616b416e520f85b203e407880968f271e4c109520d807a0f82905c15b2413463c1f05207826229da412c83b10491f2643887c8a40b183431a5203810a395a900c24d024947fe0e081fea3fb19cc8fdc3e10fea21a2791c12f14ed3c7e78f8f22a3f3092c1e251f7849e0f128fac77d10d147ce03891ef050147c62d885a90d7d0b5e39482d7045d101603c85b30809)) (q (ReplayFast.packedGroup 6 0x41522dec73116062c945518b530be61e3a2dcc3570e6208fc12880f115ce02c49aa82d30536097c99886a5233a2b848b183bf0e1e0dcc1c68bcf055e175c2ae85550ace45c4848935902e24d6c0158041009a459422e8545106220cc41b87cf10aa216c2dc8349164617c493d86ef0e0a1aa431145b98e621514419885510621f3c5fd8b230be21f2c83e90791f1e49ec37785bd0b720f3c89b82530d861e6a5fdce57202e0a5c7b74ae195ce02c499747cb8e6211ac2f8921d0adf20d441b886f10b615bc35747078e0e18aa2b7c7070c450d5e2b7919d06ad1e1e2a283230f9620f22b7c2510e56458a1abc23f04a203c457380b126aa0b4c136829b04be02fc99883ad0ade0f1c0b89163077e1c3c3898373071a0abc2aa856722e244549ad804122ca11741ab8331224e0c540be86630a8a20d4437935d17f61e1c552935f15c12fee5938bfb26bf0d249a4535d95da1e1c603435786e608fc1718325045e06cc2a2883110661f3c8b3835703c62b1a9add0f300520bbc198535585be1c441e2838d254115be57380b104be03c4128935b078a1c3438882df0ade4d548b2804100da46f4014855d055e0714179836ca6ab09449ad83c50e924cc422e9354a6b72b9c05880f1071a4a84157855d26b30a0c9abc00d01b54d56626823f0a8a20d43e4832317b54456058825f22294d4605880da824f4d440938ba0a6a743c40d8534588ca2b6290dc239036e45a68b4921ca3070d049a24a3f947e285452781b504724ad43639182a1c31f3c95943238682060c346832295cf0944078914b266a486c99883ad26761c3c38887130e921d2c16f90e1077e0e641c68ae6a69f3b141618f7ca62b3ae41618f6e95cf2b9c5e785d300da097c9a982af0aba159c1419315043e0cc41778029012a4d3c9a88c4320aa16fc59d5315845e066498a8474a6a701b400780b9045e027423a818d214a116a9a8c1270bee31629a7ca4917422bfc1a481270b7e421a573cc5715ce2e8c09380cb1d8d4d360cc84e6a69708fc0d253498d161ab29a2c183266d4ac60de81fea54b050c09f822ea1c3452c078933b0e220b7c036874b0e921c343958251266a486c99890e126860e641c68bcf254a11d422d85b309d6100a952cbcf06e603c416f806d053611749a2827b25624a943eb52b18a4e4d2c9a48201047228649588a24a697149c11f934896472c8c5aa92b315414d2622e847508b6100c24b91270a2e0b8c0d9835717ee2fe45fa8545106e216c2f8927b0e0a188c2df8b1ca68f125c27c533fa67e293c2f88a4aa68b2f3c8529340a68709441df534188b611d299fc5f70bea2a3a870c25101e24cd48708bcf267b0e341df50e1a436452c078933b0e220b7c036874b0e921c4c128933504be0eb4278847509f6063c22d90e1012a08bc852912701720bbc014533b84a2458a99cc00f002e027299bc737242708fc9094a1194224cc462d838d18021b1c1cc8ae7036a2e8c1b9829b01620d6c99787cf18ae21ec2f9872f0dd94cbe3a592d9071a0abc2ae8555265d4cc61cd92d294234cc4508825101e24cd6888871122c54cce006801701b54cc6998919d87324672998c0ff01b14cbe2e89204a65b07041c981fea6570ebc0e0822ea65307041b753278c2e03f422c532586ea0a74943532386b64c8c1dd526b853a0dd436581bb24d60d6c991c7d10fc51ece2ff8375053a0b1c3d887b322da1f9c167820524e14c8615680b50162048a967c397259d4c7e3e7835a93fb117c23689fca63b030c74c52f586b64b4697a81e2a32b17c4397823908d64ad48ca927a8bab210496845d38ba6154c2ea531b81ca08d42339319a56a4c5e87a8108a62b100c22d52db8e76090c96d417181f209e416f416382c605c401447978f2e0422989c243253a042a988c04101a548a6297818524521512987c05d04ed4bf630b92fca61b179c157530b8d8a1bb2984c04301314c1e0c8832ca60b10f44098836a60706141095301a43a48c4375527b8e6249ea97fd1ef05bd4bf607e82dea5f7083408552f988ae2f3c92052f7838e08ba97ac78d0fad1e3e0da86c70f1e078a919c5f308e21cc42a19233232b20dc3829194a5e70124050524181fa4902978d23124394bbe1108124a5db011c1f352eb87024b82974d16703c54b9e1229266a07b40f48165245a48a10f2972c15103bd4b8e4148832a5c30eec96fc1e30f1a1fa296ec0e502114a7e94f83e0a5b717f407291f285ef09e417b8028a5b31d2c8bf4181830205fc17487558f821d5296ac1b525a94b5e0de81bf00514b561bf92b0a5a709448c247978ee21e5a408c82910214b4642b8628a59f07048d052cd885240ca965c4092593180c21e46598cb21ca2963c24b258b1d2c1e252c38c060b3a960c5c5257f1d4c3cf52bd836a0ddc0f152bb870a1ccc1dd5245a48a042295cc235256a4a4e1bf9292a56f038c08452b58e621512959c1b525631b1c1ad52af8b1e43fa956c2450e7e1512883c539220d4aae39983bb0dda21543f152a982d2057c01452a7853a0d6a952c8390a79484e2a29213034948ce39d92330a85462e061918aa54701341f348838e7a220a950c2d905be1844157529f8f4e1fda94ed0f50a89462e071829d0212462c3b7d16d0edd4a6e11381b0a5331b2c20485068f071e0c0d25297a1e60cca21fc0eb087d) (ReplayFast.packedGroup 6 0x17741d187990c7e0fd63268d1b07620ecc2198ca5097e142405984a7083a00642ae82848747318c68085dd0066167402f83cd04b21ffc3b487f510920fd404683e1087213540ce84ab26da142468d84f50c9a1a943cd884721c107762ce805f079a4dc4393822d074600c47008c5f1bb6219c0ee879d0f4a1e7c6a8874f0ed21d4c63188490116170c22d80ff0c3611a423c8dce8c8f00c43234e018062167402f83cd1c02222c3f787f70fe21d3c3b587a70ea62124046808b04ca170c2e2823b08c6039406387350bea17f48f94e1b885a10cc21388670b3a017c3ce87a50f3e1d3c3b487531092023404585c30476039430e92449c0312ac018859d00be35643a783f509aa219c3d2879f0ed21d4c04685c5033a37ce35284f49ab300c43ce886698c70ebc1d985e9017a0ac2325c3af07460ecc6f08df318c634a470d83cb007e07746ac8433084e332c70080b32591191e3fb87a710cd07762ce805f04b2177415b82650f3a1e943cf874f0f361da43a9884907ea19343258647011a170c2e285fd03ba1cd44128842a6fb00c443353759a5a4dd41d983b10aa609fa9bdc01121fd4de62ae841aa6eb34b49ba90faa58315ec96088668ebf06ec365875ea6ef1cfc86547518ff61d429bac3b10766003413e537390361e924fec9fd185e118c501537187620ecc9b7c5b300f20a12945c03b03424a2a9b6c3b10766105c20c936b8aba005c142536981324d9e00b80d4a6cb110431e53638b3a0fba9b0c50922b54d7e26d935d80de100a9acc58f07c94d5e0fe83af075a1be41d0535586fe2dca528c1a114a12aa61cf8aa8a6a7194c343533d875e0ec499ac1450cbe0be2880c58b16a51ef602891008e171ef4385532f88e60492528c3af07660eb45328a51053a2902982c3af07664aca980c0530b2643fa968c643025e4b4417487c30f7e1df44318159068e19ca968c33b067247d28c8c643025e4b4417487c30f7e1df4431919102b14b4619e833f23eb05648fa8672a59317a415852b381620aa2945c159223a219a937c59d24ab017c1fa52378b1e0faa8ecc03b02b2447413350e18b3a466283ec4db23653e3e26d8c5b8b4e100a601c64d026612425d3c58f09920faa5a9c04721f52c9632186729647162c1f54ae9895e48dc8d64ae787620ecc570c06d04f92aee2ff8628957311cc8ec4aa7874e1b1c42047c78f8e1f82550c24125152a6e12f825d05b5127e24f84e68cb3197432c46ed8d8e1bb2548c58f23752a3607592c894d720642a84a458e1e1c7c31a4a3f8486039498285449443093c1df4a1180620a4c2c2808d2282099a42cc73126011ec607680ef005106f60df81bd0f1f025404980288c4749bc1de45bd836a1b1c1ac429b8486119c96e417184a203c40b8933483bb061434584d682e305c40ee8251078e2b84998812682e3077412883c715c203c457380b126aa097c0b89163077e1c3c5a689c9071a0abc2ae8555164a45c484886c282e3077412883c715c203c457380b126aa0b4c14d825f266216f48b183bf0e1e1c4c1b98399071a2844157855d0aaa159c592917121222c8c3c781710d862c843118b508b7b1ec442c872f0b79188e36383a70e5e2a7c5898b4525661a3431145bd83ba09441e38ae101e22b9c058935504be02fc8b183bf0e1e0e641c68a11055e15742aa8567164a45c48488a21153e2c8411985bc94430d245fd48598f62077412883c72662316c5a8834920311ec60ee9331151a077414d8ae7017e09441df8a4906e60e641c682c7143e29a487087b08c471f4429a8b5286af119452241dd84a20f1c1ab8ae101e22b9c05893550536097c05f933122c60efc387871306e60e641c682af0aba159c592916508ba188c0ee8a210f1e21645528a930be62a82510ca3f147617cc51b4859a1ae06cc006872b26a605248a341dd8c462b9c12f80b104a203c49aa91630e1e0efc1c682af0aba159c592916508ba0f1c5708555212245c41cc83730e261cac1ab82d3053602fc9988bfb10b21e3c006817121ae4d4c0d98149144208e492a81dc9443288453585f315da0cfc55d4a6b95620cfc5534a2195d20cfc55c4859947e29ac2f98859144129ae5488a8f0b7e398c515c2931ef9216611c92b50be620c48708a6a8c472b9c12f80b104a203c49aa91630e1e0efc1c682af0aba159c59283c715c2155484891710c461b0e3618bfa8c47188c11c8251077e0e348b1872b078e0d5c57380bf2662216451d85bd14552166573825f01620944078935522c61c3c1df838d055e15742b38b2507321c4c9ab878e8f97161c1f0478f875a445488682828c472b9c12f80b104a203c49aa91630e1e0efc1c682af0aba159c59283c715c21554848917107320dcc39583570a5e4cc43c790190d862a9454a8aa114260e9c36387cb10b22c8c3118a9b0d4e2d4e2fe8844964b0104036935b2379188e12883bf07320f1c5708aa122c61cac8b2845d1646188c2fe8a9a96470e345e7839904a203c457380b126aa0b4c22d80db214a012488647cb8d8e2154376478f95461b0c80c45bd86fe1e3a1abc5bd06ae40622dcc25126790d5e57085b906ae17c42fb8ba68b7b16e41ab823f04a203c457380b126aa0a6c05f9163077e1d243a5837307320e34157855522e242442de86c30be22ba460192b3036a4b42361cf7f052a))) (q (q (ReplayFast.packedGroup 6 0x3c1e8840f1f5610ac7d4841d08360b9c27e84391f42167402f83f3131620043fe877f00162064060848f02aa13540ce84f2881f0b0c5c740818ae61ebc04090c91f623c1c7418131005644b43d2877d02b2068484440818aaa15cc2a9802b001e00340408faf1d023c14129840f18c720743bf87a7224a032c438440f8c8204c4015800f001a124424984d509fa100c20e90b32182017c0528cb68103190409885550ae6154c63190f91c5e020465b8cb9092613f420e840f1de932e6129881d102a1e9c43188710bee19d2040c13100be3bb420184d5092220743bf87a702b202041334cb784a6190409883d10e9a002c3bb8863103a2eae0ac8673092206745d54c638c8204c46318491103a20543bf88631943449433a81d10dc214aa631cbad0c821354098842b1f4a107427e84f3092606745e1c81d0efe05625d6c6410262094c161887d10e206743ce87a3102a214c2488673175713546f947af9eb63d7478b8e910c8244b43d188530ce61ebc35284d509e11ebe320912d0f131e743d1881510a6123433a84fd0dc2148218fc6830df50c5e350934c85cf15542a984410802005c20d429f82660bac14f82688013002465942a5853e099a004c009061632e2004cdad007e161c134879d0f5e1efc63181dd06a2002418e8cb680130b9c172854f00120a92138c7ff04e20c7c2628316863f35941388d030ffe0c542c3803f26ae07746598ca1196e04bc18e828704ce1e743df82e90c9a12e4660427184e23592150c5850c86099c174829f8f7e1e72138cda71a061ffc656827119aa12cc0fe83af075a0e8437c8d8e84e708dc97042719b4a356c2c3803f03ba4afc66a837304e236c46c74271825e161c01f83cb03ba09541d783b30c860c7c4388267175609c4139826f175a0a7c1509222863f190c097879d0f4a1e8c3df877d10a60ba4175882f02b219d4339831d063e0d54119872d03c61abc437878897570ebc1d883b317862eac14e8b6a9b6b161c01f82689b6307f4662c6f90a55318e6318427198936b61608cc49b4f1ffc1874da5a60a35326bbc73907792dee1c28b7a9a9f47ec33a406184aa029c030800a9a5315542b286869a1704bc01e815922fa0ba23aec75d0fed33762d3935e9453068451447ff9a521ffc681486583a244923ffcd890602342c99e81dd04aa0bec6ed87ff1b4e33746dc8cb71b4a0f2c259864102624c148948d4f10c6177440a879b0922165c2d084d51b5a10b421383fd1b6a11046d847ff9bb60bec6c483030602342c99e8d6519aa1c5438e86fb1afa1ffc09886410966086c1118cb903fe44a44318815092613f429347ffa60a35346b185dd026212cc01e86e722520aec43488650efa21440ac85f9034210b430d8c750ffe35da6edc3031b1d348e0d08a769a17342c2c18d649a1734a46858d8f0afe0c0c6914d0b9a160c0c6f04d299a52161c2c08ddaa6ff007c00880d6a6eb005c06b536980824da29b6c011003e0352694cd2919aa357c6b2933d26da12bc6be536d83ba00fc1438c86a6d7007c06d408780ba06840435129896219048944d299aca077401f8d2910d61e9c13382871abd34a617e8d290c7e0c1499e936b1982332c65c84ad21d233129b5c13926d601240fc84c7035a05ea9b5c305267a4dac6c784ad1af94dae01f8c8703ba0a1c1448c78a5931aa433952bf85164a7c43352458b3a017c2e1808b08d20fca655c05f195547862ce91778c42170a65fc08b109a170a655c43b07e5318e6558c63197d44de2ce85c2a1c301b464a4e118ca646ba696c589099243fa0eecd2d07620ecc40181dc9c0315941584dfda2ee0f826ebc6a50ce5373e0fc80d49ae300cc1f09177011535ae01f8c8683bb34b40ee83b1076609f400683b10766478413f4d59801a03726a8c3af07620ecc155936b055134863b483f483bb4dd40ee8d210af615e46854d219bae161c69041dd9a5a4dd40ee48239026208a694c3af0762346e09c82f89a2b045c64ac043035a026255dcabb0f6a221a639c61b0b852f7619b8bdc8ccf190c42986728c8f142425045eb89663c8a2e0c03f0c8e099a1fac05f011907760ee8d6487474afc2e041dd83ba199c1d18d8307ea348c2f58ae71929191e3cf875321c117ae01f859d0c8609641e5805f052e3564323874f0f360f841f984ad0872102c7088dfd0a124db21facd831a06190c1d783b1076617ac14b827d04fe2b9c1fa80170aba17741588c729a2317b43cd46678cce356a643d29f04cd199e1d783b10766344413e45eb807e094c2ce83cb04ce44dc3d2879f0fea1d4c1f090e10b86199c2f5879a83bb0ebc1d883b303ba356c6438d1180320be42af827e9a0300cc70d4c8d80be06840464c8787620ecc13e41dd83ba360a640c00d01ad1ffe08b847e83bb07746b28d89084e35c463187ff0bba35323ffc4271ae20fd432683b1076609f413f8ae7002e1574646864b8a1210721fac42707960fd412c883f0ff64dc41d883b304fa09fc5738057002e15746408c87083610e442443f5a6e20ec41d985970b3a0a140368c8083bb09649b883af07620ecc0ee829704fa09fc6858d111a52348c02b80170aba157c2cb83cb056234042ee84271a2a106c21c88490ff60fd441f41dda6e2192c0ee83a3a6e235aa0eec1dd1a16348c2138d150b3a0f3412c8c631a02) (ReplayFast.packedGroup 6 0x17b6548821d044a14dc26985ec9b4b1be429043f380ce16841f94cf7822e11da660c7250e2614ec31a8474997b130c2794cb98a7213ca654c6bf09f1206e29b91250cea074440d4873869221ca650c555055d327602e874c8e371c6c38985370a42148c0fe86fa99371afc8e64c99896e14dc29c84a3233e155c9bd4c638a7214ec27b47578eae1fca5d6c58314ed2b4e26183e4895314e429b853b0832105c00f85650951262e18686fa90cb14dc29d80bd0bd2107a428c6f90a4d206e37085268fb70e7c37d40e98a6e14ec20c8417001e155487f40e781ce03a43a647a18a7214dc2cd47898a7213e23b6c0eb2585192632485448ddf1cec23885430c93491c315461fa4c21f9a2fcc653233d17b60ff85228b370f648bc454f997a101465444f780de0ffa249c7310ddd122636e81cd06dd121603c9276881f14bc335854121321ab21f1c39523610e2e9a28ad2854b1d0c89a4265825e190c0ac917d05d5075e161887083a70ad4729410189860012066c6490c9a0d62032c81b0f85001600283e480c70ab4029c55d0501002e2f4841c800b0134023805300a200ac007800d07b6154c2b985550b1e0f8c2c5800b020212c4098905704ca3a148d38c9d193e38cc64c8c9b058644b43ce87a50f421d3c3be876d10a20a942a7854d0c8a121432484311cfe10ac73e841d0836143c2208443087239dc1fb800500ca018c06681d103ae074c29582130dc2166a066c153019a067407f840b08fd0a96896879f0ea61e7440a8131054a39fc2118e7d083a106c27e849509aa100c73b932723c20a2c1408e4e854b44b43cf87530f3a2054098842b1cfa107420d844109fa39dc24a859d09aa13c43528e6f052a1712132c00d001e00ac08084b120ae103c7848481096215cc75282970aaa0a94132879d0e9e1e943b4879f0ea6124c778855308021fe41c5854f0a9a12243268ecb22ee3bfc21c855505ce3be420880ab1d6e0abc1b383650a2e2bf21c5c297054a09943ce874f0f4a1da43cf875309263bc420184d50f4221443d187db0efa2054098849509fa107477c85db084613dc29085231dbe1b840e8838b0bf2054c30f81a121962e42249d24509263bfa152c131056e0b0475b8edf055e0d3c1ae82a51d95103e006800f005604042588f81001a003c0158101081e17b2152c64d054a0baa2f6c4b120b1103e006800f005604042589057052e15cc16182650f3a1d3c207459b8bf2187c30e8842881f12c42aa840f083610e46888431209a0b9c81d440f88564112080c1011e69102e27d848b0e8e1ca2080ce370aaa15cc2a98e89081604042aa85731e16103c797454b8a42070c29545018a4213fe29581c30a2d124e02f8d11011610e407f8476881f106c14b82c304ca1e743a784391a22103c796448b89f61a54279440f8862110479841019ebe3c647a88641052e020420e841b0f3a1e9427e84390e9e20543b48d111e96100c22084d51eaa125408080070115102e2158f5f1e32102c2a58f1901021e7c3a98f5f052e17143548f3e881702043d187db10a61e943b6879d0ff2094c3208cf919ee02941e8879b0b3616642ce8f4b080210e420884fd0916140427f874d00b6016429085230dc2074427b8f43057e0e2c33780cd04821ce490f4081852e4df2005c5550ae6154c015800f001a0f44040800b081e102c7498e871d2a094c32084930f3a1e8c3a7881510a643a474585ed1d1e176c3cd859d1d1a100c26a848d09fa13da2f6c41d083613f421c848d1a2213542018e8c89270a5c433440b8aaa15cc2a983d109263d7c78c864104a60a5c2f68f4b00be102c3b1879d0116031c132440b8b3a1d3c3cd8d11081610e420d8f508bdb100c26a82970c821e2443344938aaa15cc21884931e363c4c2f68f0f05ce19b62158f108bdb19041e8859d131610ac788841d083613f421c8d110ffa1fec4298819107e12342f684d50cda17be35284f0892710c414b82c304ca1e743a784931eae10ac7a9841b088210e46888f4c8927124c2158f2e89ef14841cf85228927190414b82c304ca1e8c429879d102a107427e848d09aa375c278440f8ae638ec71a8e3d1c3e190489687a310a619cc3548e38801715542b985530056003c00681310016190420784f71c8e3884249881d102a1dfc4318ca08927124c27e841d0b7710ac72144f78c8204c41e8825309ee38c42dd84910926135427e8403083a38ac716859d0bb61544429877b0cea449437091388b77094c40e8819102a1e9c431886710e219d433985bb0bde154227bc25318c62eb4129864102620f44248849309aa13f4201841d1cea39ec2ce840d0aa21dec4328522881f19040988573081e32e432081310aaa15cc2a984f70efa206c89281d1198134462ce805f07e513de4348f7f0c820f4433a86730d4a36943bb881509ee16ec4c58d109b4b21a4650c641194132ae2ce8caa9983124c27e852289ef190409884910926135427e8403083a13dc0ce81590ef21d9466083f51f3d33061fa842b1f3932e614b826717571e743d287a3102a1df44298baa996f167c987440f96720a5c74c400b8016103c71947af8b3a1712207c1311d4a0a5c9458ed6801704c40058fb31d0a0a5c945908a81831354279400b801603020aac42b1cf903067248e6f052a39241618af8801710c409885550056)) (q (ReplayFast.packedGroup 6 0x1f042ed80e91a5e15e42db8673006e30b46538cc91a0217e2339c57907d600f409883e10fee1dfc3d382670ce51f066b080e910360c2450785f9185a176c2bc83eb007a1f02616c53919b213346dc4a0f9a5e15e42db803310a200dc6538e1b199121460198d2f0af20fac6fe8c8c8bf315e42db8c6518da00dc01a85f890370c246b082950bb603a42bc85b7194e00dc01a83eb0f8304c41f087f70efe056c29b81d110a11c6e098864d14ee0cf41744673994e17bc68445f987d6321a2f7c1db02b5176e1f48d8081d303a46c645478e6e486a074c0e91ac20a542a3455198a231542338a0e8a8f341421dc59122e103a6697857901d216dc21d886500960fac01e83e10fee1fc43b5875323c235ec6b08c8d18ee01b489f443b9a5e15e421d854719b200f41f087f70f4e099c68245478af235ac26685470066375c63645478af2151c1f087f70fe21dac3a985c50d4a46fc6eb819d07ea31b221dc3eb19b212ac29b8c7081d316dc43285ef1a9610ec1f580e91a6e16dc2a8857907c21fdc3bf85db0a6e29dc0ad819d03a246fc33e85248bdf10ec1f580e91a6e16dc2a8857907c21fcc42985ef1a86176c3208a770ce606746ab443b87d603a469b85b70aa215e41f087f310a61fdc3bf85ef1a8613146a58641103503a626183eb1a5e14ec2fc8d4101d234f421d8c2c8bf316dc66045ef87d616dc64c8d370af2154464c8d370a7214dc1ec91791a62176c2f784b91a96190c53b8d3923f917be64c8d370a7213c42fc919f0d4a352c31f91fc8bb714e429b8131025e350c2cd8d308aa300f443243eb895615442fc871b0af634bc29c83eb095e36ec14a85da87d712ac38d803b0af60fac29c8dab052a099c2f7879f0ea615ec2a385c48aa30fac6b4871b0af6094c1f584ab029234bc1e685470a7214dc29d84b320a6352c1ec91790946467c6d18129003e00642af863f0aca107c701855105d20c6c14145db8bde17022a8c7c10aa2176c70e471b87d616dc668871b0956052411585390e4214dc6b78d371a1e37526b7c4ab029208ac29c87210a6e12cc8298d4b1a1f0f648bc919f1ade0cc42af91bc8e3733441f584ab1a5e17e46ea8d1f0af200f42c88d271b7605246488a610e3533461f584ab1a5e12bc2588d0f1bc60fb466885751bbd334663f802f029229846d5871ba37e0a640d086a523550fb62c88d2687d734bc1f585930956155c8cf858f0e364bb466843eb89560fac2558d2f0a7214dc1f690d31b4233466688c910962133c64f4cd1829243442558cd11a3e12c46d88d2a99a315ec14b8daf07ea1d943cf8cd09b5f0a5c2bd84ab0a8e0674133879f0ea6355c2e24da1a6f6128a6ccc02f19190fb625583ec9adf1c4c29c872114c21afc27a4d578d4a46fa697c5390a7635bc2028d2e9a731a940ce84f89a67163c8694d27808a037267fc4b10ce5334614b8266995300f41f087ef0f7e04bc174832314ed326e3b28778990b00ec0ac4c7183f2148a2a3c59f0b3a349c29c8c850f42151c6388c9b029200bc5308ca9026237c2654c5390a76350c2028dea9937326c642830519b1326e2db8c9b19b234cc0b98dda99371c4c39085b70d7e151c29c814914c213e22a3c7130a721c842db85471952151c4344c63852a099a434c53909f2153e34084f28a8f32143d0859d18c637ac69c8cd119fe153c098859f1a4e151c2db819d02b21dec3be87f310d2355c6f08c9b07c2372a64dc4c91935355e2a3854d2591326e3898721246e326a67fc59d0b3e12ac25784b11b9648dc6f0454f8a9e00ec67f4d39835a34ca2a7c59f0b3a16dc4328035007a153c6e58593237532162cf859d0b2e08ac39083311b4233446ab8d391b3200bc8de8c849b33167c2ce8d571a7208ac39083310b2e46f46d08daf19a216742cf8d271aae3664097853918e237c627981a10b3a167c2a3854d0956348c0ac8dcb0efa132443492c91bc1355e2cb8d569b5f08ac39083310b3a167c2cb8a6118c646f469c4da18b6e175e0a485d69aaf14e429d83fc98e314e429d8c85080a31c2699c5391a6613342794d338b6e1c4c29c87211951349e29c853b1b5e1014699454f8a7214ec2a74d13a1fa1d8a67fc5390a7633fa67dc0b1055932c63b5880090cb33642ebc5d703f214dc26385228baf00dc65844a982ee036201bc03719b10fa625f85f8806f0fa471a8d8719f600dc2bc8e391bbd00de6c38e3519f600dc69384a91c2a21946ab8d130a6e14ec20b85d71c72377c01c8da10fde0f842568df09b43095c6d04e39899603a201bce351b0e38ec67d8d13006e12a470a4d138a7214ec2cf859d1a2500de01b857b04a614dc29d8da10bae105a01bc8651c721e7401b4da187a21e6c32686411b420c1470e4e3b99b20fa671a85370a76105c2aa843307d235a271cc2c3056a355a71acd7308563632715c13305d50fce21d83f29be30c3470e4da58b3e017414882749a9315ec8994d139be210146a44cff8b3e167467f84051a2533a61e884ad111517b6122873f24560ef2267c537099e36942f64cd18a7214ec2cf859d19a210146744e1f88ce03949894dcb8a7214ec2cf859d1a6e10146e54df380da02726f0c5390a76352c2028df49bb71c4c3908c9a9baf14e46dcc1ad09e536c691b8cb994c232e201bc57b006e09a26d6c29510cd369e29b853b22dd) (ReplayFast.packedGroup 6 0xbd472448d391a60d044ae5389925a24ac2b8538785e24dea9c2c5a30b9d4e0e0b780daa70305840d852f18486119c2a2487f8a6a34e436592f083c3054411e838510fe1f943f487810f1a078249ac3d907aa0c5c49a537da2e203740228120a6f70cc4197819505013e860e482ac8f233e843c85367844e04929abc60b24554d3e1138122a69b08541e25349831e13c29a3c5670c314d160e0839305da0db298bc25d04c20cba987c5e319f54bde119921d106a20cc3c0916703c307840d147db8e321c443ed52f190522112975c2fb0df54b860d98516a5b7168c2e54c518c263142281c5030879423e396866b0d5937c684a8df1211d4b2e00a802301b52dc619c8b709cdf07041f14d1387b20f5449a83171245250e024817a919b344c73748cb919623342b8493d9282250c2b8493b927624f42b852c9801a005c963c1ef01b54b0e1788330a583010404e52bf85e24a3a90ac23f02a2485458552bd84be097471c52bb8386129a95ac7110e3e19fc35f5299819617ba375c3790d8e19ac375528da43e18da4e9c23913a54a2e11c853f106649de06591670e35499605a82ac902334e44088d3ca4c3145c10f84e6a4bf20cc06591672251494600680170492036a745c3471d15125e27c849709f5493667d82ad016a0472922c4b709cd48de1c28aaea4572e4422f8b8c892f125c18b5217a502485a0f2c15103c927ae4f5845f13dd48a637e835aa4470d74155521f8c1611da90dc46d08c62e628fec7370a8947860628aaaa3af0bb489351bf83320cd28d5c399258d124e119872d25e2124a8d3c18709ad467e04291829a27344c749517d88e211944f5517980be49bc658808aa2ef09246365149870a1fb289fc2ed07c544d606591288643060c190513389b6145a894c23906f6497a874c737219708fc3c350c18e7614f2856c59d2581426602f884d226d42261b2822ea0fb1a341a086aea0e70504117505381e602bc0598c6d1e5a1152767d0731daa3b342138ece9cf33a0473c842b1c5d40ee9a384fa9f6316841fb4fab83320cca7d4c4b707cd3e9601f8266820b090c2a290f50209079e11b838510fd07960f2820103cd0c7e38c8711063d078610481e09f431f241904f9d8f5201e430b8c869f2713ec27c84b509cd3e466098bd706722a0a7afc35d06293d5e0d4809c96630a0c71c4b1580ea0a0a51bca3716620ce458a4f5589860f9a7a8c0b301ad3a8e7cc8ea308523e9a7a6c06b09cd319663284f89e97010476f4da58bee312a3d4c0790501170e2cf8da50f52170a1dcc739047a0ee27a1c68d081d3ade1108eb705b13cb603b84e30805344e0178d129e2f185c23a4f138d1a060c90f4f118e6e08fc2a24f0f801a4d9a3aec75d1a853c262f88b969dff109c7214ef989864a8a76fc0af03da036a76ec00f23ad3b667c884271f393b5e17e91268f8f2e541a38b7c87730c8c3e383b89d9712dc18b4eb786c202e49504e9b86c20aba745c23d1d153a561a0834915dd3a4e90a85449d1f09147454e7d9cfa3a36113811c8fdb46b48ab87ec9d171cfc93287ec909b21340454e8383fa036273fc4430c7939f62aa85530e4e378c08e8e7798da03c430c4e75898a13ea737c68d0d5d394e03791a49737119c5cd4e4fa1321512724c1c106d938f62f88b049c772e1c2f88b8a9c7303c416c4e359db6109c76c4e1b81e209240924dfd9bfa3e4c2158e9a9bfb10cc2138e9e9be310a476e4deb8162035a6f1c215044204726f0d0ad218610a47844d1380ba3694689808a9bbf045c6edc04101ad375e12481fe96ab2c042fb8b549bab110c8764dcb80de10026dcc643025e0baa6d8c249023936be09784ce853f193414f4d238af2348a6d0c23f24510bde13082f69b3f15dc96440098ffe0022043c28d010d36562ba9176881f1cb42074a3f88ce28fa55dc5ff157517062bc85c09b1b4d3c82a4d7b88d24b6a6b7c37d24993586120928c9aaf2b9c8a44c2d848630b26a4c03b04cd350e2bc920c854b0ebc15241d784a6075a554c39b1551350612781b09a7b03ac9654d3983764a6269bc23b24a1150629785409a631d2c8b14c658d423192697c38124e532de0188d488d330a4465b449f8d32127a2dec37f0b79349e25d907c9a1f08dc95d4d0984724ad2445c3cb111521c612988708fdb1cfc3f64d05808a45d255cc0f315710f0e3a283c29a030854110812299ef4a841544c638af200fc6314cd18b121aec8e54cbb8b46169439443218d1a0c8265ac0b1015a444264cc01f002204640fb80d48cc31c7c38c86612391323603b83fe990f16ac2004c7b80e608ba515c299145531de12480ef045d31c62cf82748013002465d4c6d8a7603cc1174c6589724d32628c60f0ae130b60718471262e150a51cc2390e7e4baa507c5f30e5e18a2432c0bb0a221072428c0b1055d206e1268a390f1e14dc97b47c18e92488238dc1b70bf119ce11c81e08bf308e40f145ef846e4af22edc7372691133e32182e887d704c40978d9e81d314ec67b4035806a00de2678d68806b16dc2bc80e90bb635843e085f9052a17bc6848ca7006e00d40ed83eb0262482a2f7c5790b6e21941f5803d02620f843f787f70f7e1dfc38d83031b2a17bc65a45f98f8235842ed80e90af216dc2fc88650b220fac01e813110a20f843fb877f1a4e31ec2f78c648bf3)))) (q (q (q (ReplayFast.packedGroup 6 0x412414b8fda970745bc598d03d130f3fa45fe45ef95aa4b2c38c8987261e2ef45668b93171a2abc23090208a8f1c7c2a98555063e18647f7839505f621441988b30893b4d9c977872701e631b49008249277e02cc30b934724e61c7c56a80db00963fbc628851909390bd639385ab2692092417a9333190d0bd699887270b564d24124861705ea2abc999840307aa2b545c1824d0bf644cc28c84e90bde151a9e4c44708e94ef693093b9831a4742441cb29167a220c54c4c19a5aa30629dbc31709f1306660c8522a76319f427d5397a6ce4bbc393812518da03c430c5133a5de1c9c38c934904924ccc2918c870806112c8995349a6ce4bbc0928c6d27454c8627d84f1031e139a97ac60b07aa321c00d92f4a1b31a0c86c478d846e1e341a2833717b12b0659f8b2915322b0458e52f58e321c4437d831f21b319ec8e44ab586ee2ad283fd0d917e9306627d8c1909e1236e83f88db25331cec32448db95ae236c608507f98264ddc6214fdb967a17d457a4fd39fa60a641468fda9fa741fc1488fd2a4bf2cf457a85f524bd49ce307915b277d266e4cd899d0c2930c622f8c30a4c3069c0b58ae2a4bf2ca459e8b3708c23ccc42f8839235a2cea711ce23056e38827fdc2b51ff5074e71881d31c8d493e02e9142a48f017492342d385a64e82923c581228700c48a18266a48b09849ea5229958a2ffa8c0c03d0966474a867c65f27a5262e38c8711060e262a5ffc30f0df20c52572cbff15c91e2e11c878aa19b187c5d0449d89e6127429149878e321c4437d831f130d2ef66138bbc9fdf1a0c2ca47b39efa3fbc15b9054858f17ec16391c517e62b5c5c88bb5188617d406587b29fd3108c216902a9f1b3f9c15b8f729eeb3dd415b8fe897fb40cc2109042955f308c5648b7d06f62f923f1c5e3264118ae2fd82c7238a2fcc56b81b50c5617be56f91c515ae2fcc0da871f02424d9c05f8aaf0bde09cc17191670e7a0cc43f18bfd076d309e8668ff105663dfa610cfe5057a409a60fc2b9219e3fc256fcadf18412ef67f29027056e3dc25c1c7190e221bec18f867b18a1236e86c861e858f308446d8519058d236e60f8c130e76236c5be462b88ba187c5d08bbd2532032c14e8785245209ca163c2c718261cec90e883710b611ac3154aaf95be47145578bf3036a2e0a30fc73d0c3e49ca5ffcba101962ffa5f8d39716f92ace5598ad915562fc455f4c2398460e041bb8b7498472aac1ba8abe97ff315c5ff8ac18e722ad60da8272955f2ad45728ac117e22aba60cc727220e14349304be7a69206c217ac60f072a2ec418f93a100460bd25d8c7190e220e5424486fb0d0a148a5c1c27303c61bf439e878523022ffa566c39506dd2aa627d924509f11f7e84382c31f191e2e39d88da858f30845f38acb17622e145398c23183206d406585f5053a4b943c582c68a8f0dcc1ca839f1842307c3ef8acd0e6a48744188837104e216c46d8aa916e62e0c23586cb0a8e309c3144c1f983e2f9c5658bb1170a06dc36580cb053a4bd2613c42b10ed30869dc93b0959b308c9db93bd15992fc62fa87b295ab004c01080da91b711ac2fa924e91a7436462147df984a309c5c48c21159e11ac94547c78f8e290a3c6c3b70fd21f843c687df0f9e1ce456a82730bde06dc5f848cf91b6233c1a388d29e671cf43144f2b9e563cca313d0c1248e189a5fecbe106722a225f4c13902f50b3614e82cc85eb0e545fe82f504c2314217ac39505ea2ff2566cb87159a497c5f453838e76493a992c85b0c494b56388871f1f4319f435f4bfda39e3e848d84ae383624e9c9c14ad595aa2afc559932515552b7e9dc823d046e287a24cc4fb093213e2562d3c905f11f7e3ef878d17fa2b7c5628d3915c52ff65fe81e2930f19ec30a47d99a121f6496a48db930e236a603cc0706f20e145624c0795da0ddc603449b893614aa92bc24324ad4f7e3358858a4af031492b4ef388123bca9eec06704ed4f6e26384faa7b31cb490e53d78be21bb28fec24323f94f569e48028a7a7051425353d182d646da9ccc2ed27320db27d8c0671f614f3e02080989c57190c71553cd9332117c4c452618e321c7c93048cf91a60cec4674987930e0ce44b54a7b94f62a029e5c145062d4f263938725027a41ca9e3c19909f14d1e1ea9346a78b04ec0bd53c386f22afa9e0c5f124f54d1e1eb9347277f03cc22a53bd8e6e1ce461153bb982631241a38a82a773091411c823f14354b6e2c492daa76f308c11f8a74a76b16ac1fe4e8d842e3a3203dc0ef032a01ea30cc5530c314ece6148acd06fe2fa29b3c21726cd4ec6539823315954ebe39c873d18914eb6609846b182118662aa861897fb06dc0da8bfca68f15849a353ab8bc2106a9d4c0f308e94e9e3938725274b02bc056822e93bf11b422f89de90db1c9c392938b24ca21b29d1c07308014b1e05792c6a743178c156539f817208ba9c0d0f1270200a29cec2fb06e14e6e0b7816b01b5127624e84e683d307a406d52ef842a4bba1f1c2ed07c64e6610f8330a4531f3c9145397959230449458c0ea72b003c156539384420dc29c8c3470fd94bde0a8873125ed4d3e10b934ea71f005c200525fa4be48729c6c0ed01b54e2e2f182aa94f7119453d4e498c1a3c5a466c04b01411e1e11f91fd106a21bc39b81830f0e23348c1495d8726) (ReplayFast.packedGroup 6 0x10c22e862f0b9e15541578ffb058e2e1494c8b86858f4b9c8668a1e8087010c4c582f526720b4c6828727269e34040918c6d01e21f8c7fd82c680870bd4169898b1dc24cc438f82170432046c021860d1e360ccc79042c7a75648ac81e40438e221c6424e86fb072a0dcc3ed93390b4616dc2e78043013a01b495082c68087341499c87190e22127437d83950aae42842d1871f00860c5417c83332502185c9d58ed485a70bd493980951eaa49cc17a81a925d60b4c04a92d526621c7c2d691551789355e7e382871ef916b617a8093049a16b49408e491cf90b4e17a8093012a09343938725021e4e9c11782d304b647b401481bd11b50b4e17a90c7022e024c04a92d526621c7c7f782d323f62f1692f899ba49a0cfc1a28bc485a71c6439287110e3e09746ab85ad25020b4c95f935b0c224e244cd890f133e16fc3d952eb85ea49cc04a8f5505ea3b848639019202e4cc417a81172026188494fcc130bda310a939d2d526621c7c27d84f9096a130c4c58ee1110a3eac18b8f9d8b5a3e72926cbd9066e30528fdd15506664626020934ea1cf0a1c57a4c87888e321a83ac5570d060c6418a839515893bf61458fba9dc3406480684331d713b5677e8425884a10b421884231dc13b4676a8ed1085a10c47664ed19da210cc83a4ed5a10241e42178ed4a1cb491418a50c7822e18da850c011003202727fdd0e51c7e439c15a8ec69ec3168c2c585ce9e0b011c7aa42a39fda3b041518f789dd33ebc7fd8f04884b3ba4212842f21413ba677484211ded3d7659e846b16753ce6009801b01393cae0378c869e3701b47864ee589623b9274bce9705723d8278ad0c7095e3d7273ed1891e192ff673e8bfd1e3539f625684b31e292ec62c1803d096647ec33b4ab395663cac79c4a9f9ef241241458fc293170bd408a87270e4a010404e92c9244918ae1cd92d885eb0bd43158a9f2662183430486070e4e1c946f18e8d1cfa09349e891d1045e49345d8898b01de3c345578883248d39f696a87190e221c7c24e8f9309f21bec7ce8fab06e6221480b8e571cfa491a54fc62f02412a2e1a28a8a943f471454f8343143d2c4619d8b10a4c316b413f4bcb97960cf45394bcd979a0cf453a525f96522cfc19d8b0ca49f2ca459f8347145d461672b90171cfb0a447dd462b8c563f6c96a9331230a262c17a8e7d0e3e3a348e88331110a395c80b82911f7616b47ce8f929fb7168c2c685ce9cfb18ac998918513160bd438f92d502423a3422e91d106622214903462b9fb6493c96a85a30b9e1c64388867d0df60e541b985b70fb64cc417a81211cfa093423a86170c55493e2e98ac0a48f2ca48e28b3a9fb72bd417a812108ba4cc42fd8b29167a2cec1228fdb1efe3b1c15f8860a45b2df4914d3771721481e594937716753f7e2bd805f22853a06126811d01e24932726cfdf1d020a3c7264fdf85320a347ef51858e321c4418192ea9c7f439415b90e696072bbc57f8a2723062c0a711ce3f1c4545be579937715fd38fe15e82c31c7d44ce59b8b3b08ca2cf2799cb2915ea0e0454c486190c249c253dca7b150521864308f3296ef2e04556837716ed0ace15f82b31d4d43661cd9184a15343c48e850859b6a161c01f929e9e83160c9034f3d8262160c2568a769e773cec7a084ad1e7941fe1a2833f16c941ee1498e4aa0ef04c42578a769fd312b48e94f9b9faa2bc27cac57f0af23eba78bc57b0b02161c8544f0d8b5a0a026ead05909663cda60ccc19096612bc8424c19a0f612c483b4bfd895e3eb25f8c289249d2e367bf8f7708463de2572c04915c713049e2488395c6398c4418e4095c72b8c9168f6295c70a5c1448fc695832fec515ca2b1cc60a547204ab39e7212c4259902e91b700449b54883852e0a2c72545ef9f2a3c342588f9a85eb17bc17a85a31106174433e93310c5e18343ed917126ce4ccc14088da930f399472082b71ca1236e07f871f0666236c790824d15c5236e80c8fbb1cae3dbc144924691070bd42c685ef0c5e02fc38c92ef0c1a4c3c56685c9063e0dcc1cf93311582168c999828104d6181c30590ed0b16261a3c6c67d0ba118667dd8e5705123dba307ce4b1c820a1c72b45ef85ea168c2e7831f0ba619f41b987db0b1a16dc99885fb0bde185c078847524be0494118860f275a4714469460f91b6397c1498f788bdf0bd42e9867d0fb6168c2e7831f072a0dcc998861901e617bc08c82f50b46173c30c80f3063e0e541b985d30cfa1f6c2c685570b6e4cc431593bd24c248a22f7c5b7240218aa2a3d04b056e3fb217ac2f50a8e183498786090c0e1a0c33d917127122ef41cf92cb15aa43622a3d2d50e221c6405f933105ea18dc22e81110232181c6ea85470c1618343ed930f17621bec1b98c190a322b0405f84b517e217bc18b93bd09f117be973878d15ad151e30592f5190e0e7c999449d8d0a4ec217ac2f5093a0e7c3ed831f0cf611d48b886170c1e184c9878bbd2711127617a8f1705ea04649e4811108ba4cc405f85fb261e11d45d88443155e127455785fb1832146496a8bf115664b9c572861f0b7e311224ecfdb11050bd677c82f5093a151c124839f024a4e5c0789171261e2e345de922a8a8f3be417a849d26ce4bbc99880bf2666151c8b885ef072a2e349d6922b11a641fc1c581b514712e368258e5f1ef2)) (q (ReplayFast.packedGroup 6 0x1a763a586348c670bd407e85b28a5b08e442c44e59052207a228c23922d1072e2d383fc838f072c0e343f980824f9a015c5df0056131401583f90d724fdc319852d08ba1bd42a586872806142427887110e1e114427246338a5e501c01584c50a6614bc61e83f90056194c388870d0e1e14b422e84e527fe1eb428884518dea1c5435c84510a5513969fd845888a344ac12384fa87f314bc1fc802b098a30d2227c2191a61113619d888110de423a225c1cd0dba0db21fcc3f927e1104e70984af1bb90fe62978531187e113c22e844b07f21134229841307ae1a74116852d00564b0c079802b0a5e11744ca85710b1218cc501846f1885113638b84e527fd0fe611682270a5a1174394845107aa0fe4226852f132a500c36a445189ce1454229444f8e3e112c113845109ce00ac32983d9089e03cc305852f280631444e3846f11712d364f1846f1699112e9fb84ab00564d64a00844b0d661aec62f841507ae00ac25593590a5e182c4ca8c43280a331a225c02b09564d64a0093f709f6063c6308509089531869fb940108ba11642708c5fa816317c2168c60998f142422581971c263774257842f19f20124663540b8a5a143c39454098b121a1aa03c531187d501621686211bb1500e015858f280350046ff84211bb95006211842d1b99071e0e38028a7ff08842268516a7fb114c22a871f27f7089c27353f98da2145a94ac1cd25294fde298852f187d1b5636a86d90ae14fd60798458a7e7014487f523b8b0648ea9f8c5330a5e30f29f6c0bb0839112e38f844b09cd44ae271844d045d362e2978c348bbf14d42978c2e8823136c25a85090c961594250402b8056362c2168d66805700ac56940ab8a6a14c405585df082100ae015912b0b164fb46c553ef89b637e29f6c45d0c6e18842978c42a38700640bd512b8056162c6c2402b8056359a1f8c7a7010100ae21791c31b22156c2ac85550ae614b49f793ed095a48ec9f5802b006600f440b87fb26c610b42108cf91bde318464b8dff03f20fc405990ed005204d489553ed8aaa10b421093eca7df10b466353e98966055a8e1d3e91b21130626091c2899f04bc18e84ce87e314d4299805700de0fc46f7523b895a48ea9f4d3e9095a10b4217842127dd4fa62b9842f085a10849f493ef24770f8491d93eaa7df15549f6ccc71bfe4d8470953eb8a6214cc320848ca7d300fc6c2858d1a4944ae020915b089a02cc288912b045d4f9e0598028a6c714d42999362a7cb0a546a453e3a4764f8629885330262123a9eac74f24dd4f4e02f83f0a793193417447918e8a0f02095c12d025604bc3c853c5808a01b404d53bd87621a5c394487384760214439400b817a002a9dac47301e244642d9c0790b654ec62e485c70ae14e8e34a86bea72f004c01080d6a1ab435414251e1818e47822d9c5b308014b66306911925b20b6a9b5c55d0aaa17429a4ca99010a28729a3c01701ea4c8e14191188caf196c32b8728a5eb03d4975c36326194b6607a82aea5ab16a414147618ec20d6a961c6510c9e1ca295fc235070e030c0f1436fa2b61b6c2f4836ea5430904939c383077549c60b2817523dd49ae3a3913ca4bf09041ba83ba8d231a4c3488570a49b1d2491346238482188a39ec24101ca1cf42fe84690ee9491612080850c47188c08547078e924cea1cec73508e20e7441a883710de216c38386aa873b090c238854481230e7496c408f8122000404751fb87264ca2872c58b21fd3bf65be83451729355e77e8d57052a0a3c7b150cd87fa4ed4863c5af0e5142ae65d85ca82d3121416f86172769057e0b4815f076647bc11781bf255141d654d802923de01b416f42e184ba0b82827cbcf05c11ed612083ba8c5317fc31487b505a11c2e29a83ab0c061c2c168503d8c4604227f7c03b04ce3eae88e81529f2b157c2e54f159e2a42aa495c92b125a00a27bec55f27453d3604d806900de116277ed0171dfa3dba73ec40300e61eb273bc06f013539268279031095e3cd220bc5e5082d2e3e38c870d0c692c6e38c870d0c712b962e485c70d991ede1ba829d0e7a17fc3db82cf040a082c99147b78f6e45b43e887e106b608049384035806a361a0aec587095e04c48ec415782ba000c0ab4acd8b4e173a324c73b0472192254ac379152929761a1833714b92b1654b8b3506fe2c6a556c37915d5287e39d87311851262e6238c11070a2b5a043c02f010d2576122926a8fc7161c7ca47a983f22b923c6c6d315991c9634d92c286430d04190443f8c0610fa30fc69b257d16b636b895c893f1a847d542f58b661ea20c9c193093d06060c1818085a701bc7a642c7a5062f12021c2f505a6440416985a30e4a0bd46829331008609340d481ad0b5a0b1c306862f0fc6187a392c6830f19187e6828ffb0e3e3c6c94181ad062a3b845e284ed09de12945598b8e858f0bd468281a9035a16b40498095049a168c2db93310e4e1c942fd85d30b9e19f427684ef0aaa0c7c3ed8315094a0dcc559898b08ba044c11782c701723fec5cf8b810c3e2ab24c5c7271a0239dc09145ad85ea024c04a824d0b461c64388871f021e4e9c163860d1e364a0c83a85d10cfa1bec18a8395158a15ac92242c78b46174c2e7867d0ab24392021c2f505a6341499c849d0e321c4437d839513163b8499887db15be0dcc2d185b70bf6) (ReplayFast.packedGroup 6 0x209c01784ab07ae0f6491c8991252a146c476922f11d22a9c35783210f2a0c8c1658599025e0164148827502b61df43d5494987aa0f644a4831712a948be1ea83d90d161a34a25521393720c5c4b248598a5a216411f88c69f4b461c4c14dcf87aa0f5c22e8465277e2622585d00d2022109c80c4a0f884240424e6c3d507ae272e23a847f137f03cc22d4273818609ca112c2250e5126ee2c38fa493631a5c197496f83820da224ac5330a6212524b5c7c1130525a601180151b9d246e39891689223150c4a749078e920f0247fc2ed065e0cb438b940c91fb4f543f745a18b424f7246fc7170df523164b78317137d21ce1d483ab1291217e021845a8eeb4fec22d474587ae0f649fc472f87aa0f5ca1f45f9855e49a22a1c54302e2260a2a1c983118a150c18d801d0ac217e4141844f223117e618d87450bf2511442f919d11e623fc47e872f0eea237a42fc7450bf2467446388ff11fa093c1df88fb06e648cc471474587861d148c3885f118d1d161cd8745003a15841e282192645217e2fc944507361d144394543918a260c2fc854310be1d141cd9445120e21ce4b483c490bf51141ea83d910be0c5c483887311fa246c4de924d244e02140c289cd0e560d244e4944d242521cea22896b137623cc4d28911249a21cc4d849bb92d61dd48ce88de8eeb11a4072823b010a042c94e877492d71cac397922711fd1dd63ba88f1249a272a4b4c23b049623cc46f88fb11fa0394042944d245d241e01185670c1a5014698838d0432512242fc23b288a23a44b0896f049649341cc896b0e5a241c0428775258a25a23bac0e508d217f42df87748a87260c462885f0a85251e8ce88e890bf461c1e188c68a87260c46285f9288a251c46388f311fe093c69888fd08d217f44718a0f10be20e42a188fa928f46744c148c5930623144a3497987ae0f640db81b512724a5449349478bf225e40629445125e251c2b585590ace158498d893a92f317e40e88023002a034c06183d307ae3afc75e84271d8d23661eb83d912e64a544c848c58f22260a460c0851c4922fe11a89ab12f223644da853501ca0e9c0da88bf0f264b9245fc3d507b2060c0c2864992ce0c5c4dd45f9917617e445f874b0046159c32482af248608648b146498bf222fc3248833280a467444b8391118a22c63988b0a8c93467444b85f9117e227c32483d907ae4a5493b88b68c930dcca0245f9a33a225c11c944511621cec23285451066459c32488c10e92227c89a88a70bf20dcc1e045f987b20f5c94a88b7036e17e2459c8a3062e22ca324d19d112e511445884650bfa226c2df86488bf3032c2fc479187361e42a28d45113961cec4e654518e6a1cdc4e4544f87320efaa26c46708e226baa25c8e9062e23da439c5bf10e551261579110a88f17f49c151b18e8a0e449a691b08ddb0dfc37654458c2e0f541eb80fd08b5510e1ea83d72883182c22d543f8c16114aa1ec7172641443e07e910ea8770bb49f354398d2e0cc410b83c6a86f154c2af85c718c150d632d84a0a867429497e4f5f9ebe0c62751c247265537f66fe8ea2a86318cc888542d86f24f7a28ac7290a2a50b2a17cac327cd48863a59220a85b195c25353b3a2922a6219ac2ed066916be2d786a126b94d2e387933a88a306d41bd80cb08a149ee2328b36a1130de43764f9981e611cc0914f97847249ea795c5e705592e863058f2a9737060c1a0934a95870c9484445958cfe1652556d3b3155a2b0c1c28c04955b0ddc55649f193e22e6c5d04f178ca6129a3f1cf170fc63e642ba8f9681eb0ecc07a80bb045d50ae34b8334968b118c5a2542981e603b420d54158c860baa904ccb501b535ae2c38d6aa37f03c416f4005800a0f9a764c0f30c1611cc3d648238b52307a21ec68b030a11a42fe80e5087a208c26b4c1f831a2c52414c643105122269048156907f0dcc60f919a8f3322247bf82bf1d8d1d6657a89e9010a290a243c6a1237d0f4628490ce84af416476482bd1fe5028e1819126805b017c2ce83d1005a15d412b80a30bba20fc3cc87fb0eb2121c93744bf897e5052a13c59101b9014e20e942300a550962f2850f0839508e0059241083102de05b84450831508628881eb0a45507e141880300e24442a0ec2e7088243eca0dc00d001e4de420054198b162b4a690cd210f49505e3a78d10a82b194ca09c509094d504634b9282a81f0bb48f441e3836a0dfc0f151f78e9247da98fca9103fd1e1698f8784a3eb157c2ab85d09057196417c4813819609ca283c4090d9606ec69c850710560814409843c86bf190409891f4821b0d7c17c4107820e081408647958752060c3ca540d843e0db2a05c733036e09ca971c4090a0f15149718506a80f0a3414886aea80b1d2c1e0525788da495a9ebc72f27ad500e3a5933a8c774984401863aa73f0aa405a939ea3170a1c1448e56a0f741ec7dd46ef8bfe1bba79fc23523153cee79f84af20f1306660c8f3aa803433c18b53c982664f22778c71f1e360cca652c6a91de100260048ca48b9b158c2ad85cc8b9715742aa85ca85c3097c17053f185ea127a839c3b1032241cc9f3c697066144ae177832ca11f162c91f4cc7a5ae07fa630d1c90c69317e3a38638932b1aec9314881866e09bc7dd48298b3e0c7414785c5108e43f43df8277000e0ba240fc04f22e9))) (q (q (ReplayFast.packedGroup 6 0x5fe0168999030a260c3158999133e009c39b81850a86260c19091590046005406b839b23da08248f58023069e159c158894f053a0d4c44d817f04de3edc1598e9686a711b412191fd018e20dc3b892b6864324c4228918711e9061601391ad1062209c69c8185288a0c844a9895d12610c864cf91590bda471419d83751a2506164cf8027134645640c2833b0fda0dd4497412b8906469a016c321133e009c1ea83d707b204ac1e4802d136e27244e19159137a11fc9fe402d82560f24a229451005a26643658531288a51441d3899f07aa0f5c235853d10720d4c42185fb08fe114a1a9c68b0d1a25243af817e805b0e9c4cf802707a60f541eb83d9136627044ab8507116e14bc235853d01c61bbc2ff8243185a20c441b938322da21043b8842b08660b3c364810b213600b484f412ba8a20f4c21c847b0256150c28185fd08c213fc4e08957116e090c51f8c2d270602fc41d412ba8a210fc27f89c1138622dc22f853d048a28fc41b93830ee204aa190d45106420f241a985c30a8610fc27f89c11faa23e22e1d4510a0617f427f89c111f2114449c45039392270c4ac845f10210d4e19083c90a060d4c2fe860312b10d4e29a9451074e267c27f89c11386255c22f90c1106220e48b685071086461c4c191c506a61db2283c3d507b21a2c34692128a07150c19083c928a210fc4c884ff89fe117c28344ff874e267c0ad887e887f1c142fe89c91386091422f81bb25c50f26a2883a7133e009c4d189ab135e269c297915908d61b2c0c2853d0d1a20e442185ff12a2150c19d93768643009c1ea83d90bb61c7c990429ba87a06e61eb83d909fd04ae215829a820b442c3d740c9808618d2013c99f019213ac013898e8193266401380c907aa0f5c1ec84f9062e140c2e1845d11ae041409580ff1d9210fa095c45d1e2220d443787c9107a08fc3a183d507b20c5c39b852f0dc212ac4af81830682432c324825500ba00bc23b832120fa0d041ea83d9062e14e41e494452886182c334887301be08b439486890f2a1ab409586430aee19d443187bf0e9a06e444741058192009c4cc83d507b213e418b85030b86235c22e87372306180445184772886037c08280c71245180628c845d230625947888831101e0f5c76489611a7a25242a1851f1d16248c1c088e88b870f5427c83d707b24ff40648503279a186c18b89990e6e009c28c86ed0cca20d441888d7115a26444af898910de203c1a0868d233e432c83e91831a7a1ab42bb85c28a070f541ec84f9062e266401380c90a320f5c32293fd0a061804376c0ff087f1cdc29e8831101e20d4437873711ae257c4c4818306821a34865907d23061924a03802f0f0e45e421f45038e6e14bc86e8665115a20c412188d7133a2644096895f1312203c0c1868d0bfa03943ad8503108119a61ea83d707b21c5c38c87748ccb3c448fe88928c9308fc7494645819211fc02189cc804f266401380c9074a22b48fe88370ee2090c28c8991004600541eb892d01ae031c95b894f288a11dc7798988874b11b4456402787aa0f5c013845d074918066e7899c804f009c4cc45bd8786260a013c5bd0192146428f83c3130626444788027003a008c00a892b07024a2a2edc3d507ae26fa2dec4d509f112461a393311305109607280e311e65114472440d9fc63dbc15b9018874b4efc9e642759fc63dbc15a8eb8841f1cc4950915725e10826013801d0046005449540c993422664104890f133e03241238275041e0914a27898284eb0d1419f8543130647ac913870f2506257a107c0c909d6263c28d80c90e6205cc013801d004600544c8921d106a20cc43788550bb6198c49585f723da4c2c1b98318841323c42b585590ace1584104893d041226642b085590ba2240c0f1854323d647b46ab4209a3da149c1ec80230ace0f5c94a82af25963fea0f1c34522910696139893a819303244cc415b87aa0f64345868d0c9104b61d283ab122103261eb83d9025a074406492950a4d032646b89a1025a1cc411c921d106621548b388310f9e0744255815b13060e148a4939112fe1b1c0f185bd23ba21648b080c925a1056e1da85430e6208e490e883310aa20c440781d107a60f5c29381a506e64b2c212820912f2249c48f815b22d21bb49eb889f085624fc7648a8d125d082611c873107ae0f6493e80cb0d824b848b441a5876a150c3988239243a20dc42d883322ce06944a5940512fa249c23590ee834b0dfc86f81e283470dfc8ed418587aa0f644b08317134905fe1ea83d91165056e11c921d107a14bc48f83ab01c644843ca81851a2504b646b899f047e2684398812d0f0220d490e412d93420f541ec93b7025a0d044a388ce825b08fc398852f09560f241ea83d9243a20d4418886f025a209c5cd81a511d222440be8209041e06140bf851b12c6259427386c524ea48e43448841081a056c35686af0b3212443348a6a825b08fc398852f07921f24096815b12be060c346832120fa0c8c0d186ad04b204bc2bb82910b3e017401791250eee43f43df879b243a31c444788310c022a9a0adc6450cca1ab2096c7c9047e04b40d1818312bd04b611f87310a5e12ac017921d106220f413a812d02b61ddc3df87ab132206ec4af888f8d1a0c84a0a86ac8f570f241eb83d9252a146c476888f11d206e464e832284eb) (ReplayFast.packedGroup 6 0x113614e85ff0c5a189221fc7170e1e0e349a6836c884b161c5f844098b5246f21efc4db09090f7601e858323210f66079932e87af1acc35c872887ab12141e9c5af25050f263068ef0874b1a4c2da4353808e026a168c0150dae1b6c9d84187847208dc11a89fa8123098412f86dd06e1022611b82351151009e28b86d10a55008e0cc86a11f25007675f902b0866410a00ac92d121e009c0ce8015003a02742ac85610046186c2e791ed0bea1b0a013c99911ae0244011802707a500d62c183e0804f373c1d24023933a008c487801d006a1584141802707aa257c4568ab923ca26244a780eb0c0609bc168916d0fc221744cc4027804e260c1e488ac8047005400e80ff0136008c0448e568047061c1a9802287a702249bb4353806a0d4a1e4c7472675061e01a818706a7267401387472676260c00e856105064794487895f1102253a104c7e7076d061e456890f010a235a096d2eb062100d61ea803507b20c5c00e8015013a04b404480270d4a0f4c1ec9015201a395c80d80330c823fa2096c54f004d00d64ce8999006a009c0c6809128760d4a01ac02709de26341ec941123d6063413683b1011200741e98015035e06b404d8c1924d203c435d8035285e0f2204cc6970615008e0488999041222b412183a524ce0dcc011801523ce0dd4478897302d6091c0e080d703fd02464b580268113024404c8027003a005446b88ad013604b4487899909da090c297898f07ae150c4c191eb129e1d248fb941112be061c1e19227071a2684478892d12e606d404443d7804e026446b833712be47a40c682ed06a74f444b98fd511e102460488027121e257c19b8352812302440138697013215642b088d7133247a4a08824523d65114176898912e60f244ce85cf08ca0c2c933837913410f2601185670bf1026604c890f06860246048898286a71c1c4c14321a74613ca185c7411f410a7e7bc85c120590a6e061829d1d5908563a483c105f650e20e9d18b20f502660ce801d0ab2158400a809903a647ac8f6890f06860cf44c182150b9e220a10ac0270e8e458c10b812b12bd074e2a18343121d06e671181d282b720b43b7888682571a5c19940918e0e009a044c0e30f264afa016c38d1441009e0ad802708ba1cbc9e6402782560244016899f004e15ac2ac83d307ae0f6404486870a4214ac94a89810cd6085485f90a31fba12bc0fc8f52811304ac048808903720f5c1ec903f07ae12b48224089825602240dcc3d307ae40aa044c12b07ae0f6481f8091025612bc04483d71e5d022604883df07ba1be4095802d07ae0c141868089212a418c7d3829f057e06e477b408982560f5c219808903723a7c1608eda837307e49654089825602241eb9000811310cc04883df07ba06e4095802d133e0f4c1ea83d70266193414f82eb1db23a7c7c587c312d2045c3b480ff0922390c02f8088837304ac048802d07a60f5c1ec909d216e06e41ee83df095e42f47a78305061a0c2c8308fa3212642ec160829e83730f4c1eb83d9213a12b485b412b805a04ac27e88d88257266409580270a42056ca218221288a008c2b381b9055a1e320dcc15b07aa2ae4a22802d133e229c4a58353124d04ae0dc8091005a267c01383210e6e14f441a8821053625dc4d385230a421b4c1cb92cf048e07041d780230ace0054156816b268a07fc4b080d70d1a04ac078910713490a6e204829b12ca267c01385230a423e9419d85ec8643270420489aa8373009c27d415b933a06e4048899f004e0f4c1eb83d9252a056c19084250792148c8c38e6f13060c1419d900d2022109c79d442586420f641eb92950122267c01383d30a46461c4c1833b20364054256900c86430f641eb9295004e14820adc15b084a0f641eb92950122267c01383210792120c4e289650a461b4c9a2442587b20f5c94a8091004e15ac2ac86870da60f242418965268a148a1e4c3d307ae0f64817903f084e41420adc3d907ae4a544cf873507aa0f24369895f062e4d1417689b911ee46c44c1815b12690f26048899f004e15ac2ac83d507b21a1c46283218cd617c482c41b9805a25ca0bfc0430c71056e0db838110250246013898c805b00b4013809102fe267c396815b037217dc49841b9936a23d41598983073214840dc870d23f10ace8449231235908561eb90c282b7267c0bf829b02b6260c013802d0a4214ac0dc870d244d056e10a815b0e5a0854375844d12cd0ac66f08fdd214610ac775429b87aa0f6418b802709e108061008760842b1b1c122942c834b04ac272888c812300b40e88027012214a20bfc02d13410246016802707aa0f6414d402d805a1474011801501b6024401687450442085401385590ac20f541ec812326421c3c38f85d10c6a2732048c02d0e8a06cc28e83a7133e024447d88970e6e090c90e846d107a1fac21281a502fe231a0d2c52f07aa0f646d08795289505fe39b83c31306497c4714091805a1d14110834f133e009c0bf80910e6e5144a2181a4812300b43a28215012243644c141a59176031445f417f933e05fc39c85bc82ff0f0c4c1809186ee00b43a281b3012222ec228889e812315ac2ac85670ac2495c0d2402d933e00b40bf89c112721cdc22888f9012222dc236824306a615144ab883d0a861fac92f409187aa2ae404889a71306117c0c2c37525cd)) (q (ReplayFast.packedGroup 6 0x8062da88e082070dac04882370572038c1208201017e040c3b887730fce0b3c2818568846f0ae412d825f00fa021411b826f051248442ad423784b60974104d07b1ec508061b582b90036097412f801304023ed4725829d012e0674440855a84030dac15c801b04b6097c009826f04023d94720829d012e06742ad420186d60ae41378091048202242ac837304c2006c12f8013050e0edc3f48201012e394472a829d06aa121a100c55906e60ae412d825f033a1d7c2ad896d053a38fc100409184120224461855906e60ae412d802104be004c44e829d114a02441c9838d116a225406988a90d8a38fc11b420986d6006c12d825d04be004c450408981120dac2ac82b90036096c12e825f0026117c1cf88e111d60a747da8f6504de0a2445f88e681130dac2ac837304b6008412e801303a20e6c22f80d301121bfc0da8567114a249429487bb263a3aa43b8828704111bfe1b582b90036096c12e825f0026117c37f889d114a0a74450cfb51eca228414488bf8ebe025c72846ff8dc215641cd845f0dfe1dcc01081d10026034c1b582b904b6097407180c5117d121e15c80e30ee60eac130825d04de0a242ad89210216121c0159303126522fe74c92851d511eee15c80e30042074400980d306d6096c12e89250a524c7477182891d511bfe01081d10026034c1b5855906e60ae412d825d0fd21bfc0718569263a030c45f8ea912e20a1c1db45698ab20dcc2b48d37076e0cdc2ad46ff8fd21f5c2ac83730572227445488a524a64a9a167c29d01c61eec3f482cf0dfe497a45fc2b9053a15641b987bb0fae0b3c38292a68ad315642b489288b6b16d42ac489981864c621b5c01b0026240444c809706d60da244cc90105721564130825d04be1d7c482889911ba0e4c484829d1f6a3f8418e8fe291331d7c48288c5123a240444c855905720984010825d04be004c0e880c301a622fc1c68909053a3abc753831d1d612316480889905721564010825f0026117c1cf890901a60a6c46e48bf83a21b842ac890b07421cbc048891291430ae444c826f11410dae1b5890c85c3098412e82e0917b11fc22c48bb8486042245cd167257d22de4928091126d22ce3408314915f01dc63d48ad81862a82455c0bd0bd20ab2453c247166607fa451c0fb0051227e1c092e69137090c9ef4897848e087c0ff80cf01a21db2449c2f508ae16ca000c001000e0562448c04903d1223e36886fa83d302bc0f4488d8c6a221e38f87110d7d1ade2d4825d0b121adc35892c30bce15c243fc5a90b9d16ae2d590c6802b0054a1b4873802a4bfa1fcc01507f11b5600a86d490db005463041c7802a071a431c015198d217600a907490b3005496b4855802a2b92348c0150d21210e00a927082bf00540af4841802a4a5a41dc0152761206e00a90a8902700549c04811802a3142407c0151035198600a86608f1f00543c741bd802a06f23d8c0150f611f0e00a935a8f6b00549544163802a058a3d5c0152229185600a861485ef005417b4793802a448a3c3c01523911e0600a914e8eeb00548bd46cd802a1b323b7c01521e51db600a90f0832f00540cb4029802a00a22b8c0150ae115b612d825d1aad15a61cd89448ab715b42ad85690ac624843af88ca8ec3098412e89b08ebf098412e918c844b088c112475b8ab6158c2e8474584c20974a15473d8472246a281c7330a051cbe1c2940a821b050408646ef8e9644f2376c57b27c91bae26493588323064489546db8e7e287a364c0b125d51b0e0158cec8d5b00ac6bc467580563742334c02b191519960158e088c9300ac69f46458056366a316c02b1b6d18ae0158d188c0700ac7054601805637da2fec02b1c0917ee0158de68bf3005416482b923dd176e1d48f12830309640c045cd8bc621b22e1c2971fbd170611993d887730ce41dc44e589ca096c12f8ffb03fa15620e9c1d31ec63dbc1468e408a8f151c7bc45bd84be3fea2dac399125115662ac84e48b5f03cc3d6456b88de031c2fa91f28acf25c40da88ee84031b1c399908904024aaa11bc2372555156612d825f1779153e10b83c48a5323ac06188a489cb15b42ad85690ac64e221b4d39706d10dae455808511a90ae64a6825d04be38e415c42e19192463448242b985722534272854f08f50ae64a6855905724af41b582e108ce153c45e42b98a52253415c92bd11310ae615c80ff0a52253454d87111216096c010825f0026489c0698ffb12010ae62ac824324ce0ae4130825f0ac3400c1a88fec857325342ac82b904c2097412f8a9b23260b6438c939312f50b86272825d04be464c4d642b98486499c272837305c225d4492825b04be0ae46bd82bb05823da215cc25b04be0ae415f8f688ab314a448a454f84ba097c8c94529929a097412f91930a51150e39992a08a53253427292bd0a52150c1b588bd08ce26b22a1c55b0ac6096c12e85cf153d14a64a692bd09ca096c12e825f002626a44e388b906d609ac7bc8fc3153e01f4907828b0b9a1f0439e89848a0f0394311436b929a1394283836b1171141e4a684e508e211a44d4436b88ca22ba1b4c25b04be06e2170c26104be0da41b582210e320b82281c3790f6913fe1a1924489cb03f430b82e08923156c2b185ce834b1a3c0d2448388d64b9a230c173062902460e6809088bf098412f8395239d) (ReplayFast.packedGroup 6 0x17ac06b48b58842036a457c6790c6922a642c80e8827304e401442f3875e0bcc452c5eb0051228690d89ea857f3de476082bf2041227610d822d0245225638394030ba52226387871f0c71066e09e819a90ef3dd481c48698b0a3522418d315203120ae156882b26d520be02183a090570ab49d0855d18be173a3ddd283282216942e842b58f7620ac77782b51fed20ae15b82c31d65209e1d782d104391f9e75490e71d711eee74e8f9f057a3d9a38dc1c9038a00a2365c60b270919ce998878d155d150626593328a0b18dc90c910102410f3e239911a874f086494d43238762063407442cd8bfe0b32100c489219d06060b0816f0bf1053e12680f101d1052e59e89dd16764fd493d40cd85da0e3410040618d9608e42a08831104e21dc1e781b70a0a20cc8b387cf106a1f241d387370e3619cc1ad8359019a02940a7814b0302300c890881d00c21f1419193c880eb01d403880e88f57143478b47a1852e35aa3c4c05f05320684017808c8eeb127c252475f8b0648323aec4b3105e463c01a4755806a1fc43a991990a9a474a394cf9d28620bd2358c11b022606348f480e9101e18fc35881bd0172073a390c0b901d114b6363837f0a591c4e12581c1071e07fa37fc6511e122e4a328c5f51b490fae08c83ea8c9f1a1c367864f0ca218bc318821c8d9f3e543434037806e22ba35bc0370d6d16ae01b85aa87af00dc1eb40f5806e03d228ac0370a291b1601b8ea28d6300dc5614679806e445a32cc037273d195e01b882a8c7f00dc839460f806e42aa0afc03702bd17ae01b93a48baf00dc32b454f806e4b0a29dc037219914e601b90d48a6f00dc92544f7806e4ef2265c03718ed128601b8cba854b00dc152440b806e102a21fc0370cb1108601b932a87d700dc3d543e9806e4a921dbc03724490b5e01b82d686d700dc3674369806e46e2174c0370ee908be01b86b0845700dc8a8421d806e1ca2074c037045d019e2659300806f00dc03384211ae600dc033842f085a369c6644067806e0f6c1b5853900ce03a427884f9035a12ac26284b5033a17aa074c0370a7203a427884f9098a12d40ce83b7045608746618f3d199908ae01b8dbb1e7a370210ec03700720edc074836b0a7213e40d684f10956131425a819d06d208746c3857920ee29dc44483eb03b60bec6e3421d86d603a429c84f9035a13c425584c5096a06741b4804504560874390858d05d10ede1b5853909f206b466c42e98ba610fc174436986d200dc6618ca7076e328a1b4ccd9006e0da42a78d2a86d300dc2c3908520ee0b0c70a42e9866634c45e2406786d20674352803706d60fa40d6806705d241dc2bf85831c390ba601b8cfd19de12b42eb406786d60da4390871307d206b427786bf033a1a9429d8539045614dc30787a1094612841988129003e18fc2b28409083e336429d853906d613dc01b83cb007a46046fa8e0d1b82368c6a58e0301d2096418e8067199a0ba405287548c1f00dc29b8e1719e6160c5d8803d09661b8489c888887d30da40ce803706d61aec6c38579035a336466083e886d321a435280370a7213cc25584c7096a0da46778cf319fa175e0748641194600e48e94369806e00f401b83db06d1166e0369278806f35a401b836b0e2614e439084c309e22c8c35f45698abe155c2e740e981d20daa010c6410041153e79e8d1e87d341dc70383e90f4238342b38d9c8a531e7c3a99136876f161c83b43698a7214dc6c985290c8619041b4436b86d60edc2b4859b1b8214e425a84c709f236ec67084c30d4a19048c08daa876f15a4255836b0a9e130c25a84c7076e175c6c986a50c1e3394679864123a5183e3528d690b0602246c045eb99de38347038f411ba5175e2cd87888a9f166c29c84f906d6327c2b484b51922190426184c7076e12ac352854e8b6b190c18e8daf2226367a2cdc569098e29822b4c5390a6e32e4279816b0a450dae2b4836b1b0d15a62db85d7043a08ac0d888688acf160c2f5454f98fe474c64f45299ad2474c6c9450389860012243c75d0b41119e018805d0512023222fc01f055d0dae262836a887f01b48e584ef01390ede1db803d006631a21dbcce5005e31fa1b4c3691ab908261048adc87330d145ee4105820a313a1b5c6bb23990da62cd8d8086ab0104167c0d70537005c04d4275801a4dd211bc295052639e2104d3c31591080621f939906621c342a7410588ce11a462a4103a42e494414040d38cfe19e42b84097a8062212048d26f05320412044c1a106bd00862c3803f095a353a00dc4b72479004e081836b0122156412d802104ba097c009808900360e341cc88eb01a614a4100931c8037022404880c700360224081836b0ab2096c010825d04be004c04b839301a63a64100cea9050e09d204bc2b904ba25c4468875f1102256a00dc08906d6024400d8013033a021404b83688113040c04880890ab2251449288b707260e344708929018a1cba081c36b0572024412d802104ba097c009810303a2034c14d820100fa02142ad826f0411080612f82b906d60244081802100260744069829b0ab202241a783a100360974100826f1c96025c3e08fbb067e2502100c25f05720dac04881030042004c0e880d30536006c12d825d0ab6067404b860e82070dac15c825b04ba097c0818201053a3ed47b282871fc5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc31e81791fae096c36482c5252202d40778362858b221475c9019058a402a364ce8d060e47444428ece812f05e41b0858d26d645d48b991cb0ba2003c74691e50b4a0ab4153896105f625ec1988096854f20fc610919a83d3033c06881ed0d9105e60bc8361054e032439381e924d2500c0888119116a24f46138bbd02221174489933305ba220c495492d9f1a40ca495cbc51255244e08c80cf01a207b449989390eda220c48648b5977a13e44118199126607b44c783a083d3500c0bc88b5054e1c9c064811102320d8430d81e9122624b449ed10d11220c8a489c1110232244c191893c916b02c412f8111023211cc9da88b5055a00342ae8400925b044408c80ff125a254c21088d11ee2409472c829712f9254e49980b10222214467b855d25920a0a496c0b104be1db40688bc511a224b47b89025052e396249ec0b104be244c499876d01a22f145fd892c83d30a9c39380c9171e29140bc836108e624f49e38933122607a49da85b3066a26120f4c0ff03d24d144688f71204a39642e1901e83d302c4088885119ee15542b281e906323194343493d81fe22147b790191cae405c2e182c1201e402c489893d09f10a9e0bc83610c620a9c934933b177a254c1ca8393266649e44c68967131f0734293498d89f2208c0cc86a1066925ae6a68d89056e340a4a9c953177a1d6c4b3821f015e07b4999836292cf044408c8323178a1032351c5a50d45254e5de84f909f6208c0cc83b1023224cc0f688db0742146449b4823910a1032153d36b02224c1467d885123ca472c0f485891ebd05e61b0847302f20324a0185051ff608b41534363849a254c8e842a79ff618f44978504845b3a341168db101e2259a0bccffb06c24dac74094030c620d841168ffb0a0a208c1b184a10ba216241ae84fb12d63fec282835d23ca0a9c7fd825f10620c54442817902ce09e4014496ba6d63fec1b08e8d055a005c93c8831065a2212411d36b1ff60d847468de3045a263c155896b029e008e01184f886c311cc089811b06c234140228a4501921c9c411804501ba44bc12d821f02263e4c0de8929901e149a42ec0b9055e0ab40e2860d10b9208e39383b71eae03a21b0c1170a0a3fec41183af06c20e3408d8113131a03a2411c1171ff6044c08d85051046500c39380c9074224a44c6c98d1061263e23993b5130926360d493c71109208e9b5896d05560abc1d992d92672208c074498986ea0e0c56348f787020e1c1bd8bec916b02c495988f71169261615582a90aba4e3a4c0c981182e0df45f249838e861bea4c0c38306ea2fe24bfcd4d057636224becf71204a396480f857b0062426232ec65d062114163cc8f711d760b0c81343cf8a0a0f3c31c860721da2cc24bdcfe320320af475c440b8956102a032c4d5206a3ffc26d8065205d1cbe5438a6f143a1cbc53f49678492259a4bcc3490682276a4bbc911066125d6488928e92e74e741d049718452086c1388d05036125b605c8e9a92d70abc96c85a9268d25a61d982df05b64bd433c45399666443429c4967872619624b2c21b045206c24b1c0b9055d25866828307074e4a424a7c6b5104d1b263b689328937126c293432b876649a48f2860d0d9202c42d4920926660104141894f0c62087427b832b26d63a6c499494fa27a4d9c3878743129d257e08788c292bb171c41382e90741256e7a592ee92b31cdc3968c5892af02cc22d4955834e252229cc5a90a71254e0b7881292a306840ae494f86621b5e17683a084570ebc10e822b0dad019671580651805253617787b091cf1db4473490f821e045402081bd019e243a484c9090cb122ce0d488c306c21962192c199064a22cc279494ba3e21afc34b8284928b179c4a249498bd6036a4a3d127090925161b182aa9283175c8d7493f8e8e2232064c743019108b610d822d023924f62718932927700dc201493980ea09f249bc9330bd6073a49ac4b72601245637989149267046408880e8926301c4141492f874214ac29384b5252924b65948b4127662cea495cb291d1e2cea494c1f101d1249e35084f8924b0ce458c46d78dae15c2190c32109f51c0e121889b0e06103a491c6a90121248650584651419247e0258dea923b12bc2598f0292370fa48d749158dee0872050c1fd0141244e1b081ed0741244634f869b0ae1243e3b680e89217179410e490986c203a2366ccfb0aaa45c235bd175009e16342ac91cb23be16a435b87470d2e13dc3668313104e179c36a865d0dbd23ae1c38a7883030864113818103611b362ac86cd11d5184630886150b5a0aba482c6570625240e10d822d024923ee24f84f891f3091c0ff47278e2a1c9c31a48f7832e323247ac0c3159123ce0d381ab01d120a63548577105123c66f18dd691df18f476a48ed91d61c5c18548438ab2088410c884303fd009e013852291d719f4474c7410df5239e0e280e891cb0a0c42c876f01d1238e38b870d0d7d234647188d11591238e1c1838115b923860fb81ef01d12376152914d0a4107a608c81e891b3136c20248d793f211b460841e980920fac0f4807491ab091c883484f81e2045403692c1237a21740e2832287e315ec89b83f1109d23461c38c16919f138c1ff48cb84a2048a464c05d0b3e32fa463c24d0245231676e88c3835206bc07448bf975e294c1a38bb8916f) (ReplayFast.packedGroup 6 0x19431b845d0d3a27024dbc5b30206008c137422d972e2df44db822c8fdb2e443f68b7c936b26d452048419b62149a081c0650206117438389c0845b26bc4c741038e8e08b42e3913d10820484081826f10824d9c095484184de1d1c31c913d0d2e4ce479c8f1b06664624420422d845a09ba4aed22b04d509be137806528062df231dc50b0a4109be31d826f0e8601941dc9013223648aa427ca0f201918ee22e8065077248a2137c26f00ca0ee42f6426f8c76213c03289b904dd18ee4278065077218ec22e83b51366263a31dc63b0c6e01941dc86b50b924df4809884f076a2b7c30c8f39137a357c2e48747076a0194805935712b918ee3a3926b0c7526fe2a98555268e2c5421082ae909f0924427806524560ed44df484f9f322ae442783d887730d0c19b8a3c84df01945248ba316da0ee4136826f23ca2d7a4e4cab1070a2ea24e3c37716f5260e42a86bb130527161a1937693874ddc5d149c1935e48b24dfc9af245126f64da83431372454c3f48839236a2e5a4dcd237174926de1bc8b74936b293c1c28a1493672e5c1c28aaa935f2df41a18a42935b05bc0b0802893570fa425341c5838a1e3a4d2c1dd134a0a341438c6a93530c8c05d878e934f41fc5c4833716dd1c2e1d7870a934b077463c82891a0d268e27c86a1155126864d08b89068629324d0c34506922902212c8590849267e5798a2706722bba159caff15e62bc439882b2933b06f4461499996fa4b9c5c8499184da09fc1b4c1dd06d1263e5be8e8f172126362d5893a93132df42f68b90930b1574201432b865629bc1a28a84926f046446d893691cf010496088e700511c2e04e871b118500260048270838f071c9f640eb81d61c2a4becb35067a2f424b3c7312469258651a8b2f06722c4a4adc2ed251d254e39c8ab4929f0dcc46745178a2e12d48d7493d8c1a3c6a411c0952442208c46140979ef23f0c143901280cb025c0328636925f096c1b149138aa615749ca80dc91f749fc7b148f788463bd2464c2b705863ad21e7c57b00620f3a415c2911191208e04981bd084b1c6c1d0441f8aa6157c34343cf852e4262064c0bb038e107a044c02f0111019603287470192025c1e7440b86920d0c567435d9c36040a032c0c924320192195c34906863052032c0c922e601941958f7e80cb0d7403292690b52032404b810286bb0d741958065019245cc07f892d084a3f221aec06524d203248b9835d0b36261a1aec0c900ca45cc4c3835d2442032404b806522e625ac5de81152582256c1db435d819201040329173012e10344118bc50c721c7c8aa432b819245cc032832b085a24b2195c065019245cc04b854680cb4dac0648cfb10a2019404b913d0e861bbc06480b10c1a47942d4882b1c362344195902680cb03249b58cfb10a247948e585890b1623dc04b913d0e861bbc058860d0b5220ac70d88d101e2480458d834f260a23ec242842d203a0d74205806491f703249b58cfb23ca025c0588ab92396162c9b5841b166123de04b913d0e861bbc06480b10c1a47942d4882b1c3623441959020909f01bc9604823819245cc4b5809724d2166c020875b0e1e4554411890f01b602cc598482b8082213a3b0c5e70555173647b8989157a0df456844e5a0f23b3415e8ff485a3179c10e41e9951629ca064c09702424d3c6828ffb0a0a03243a385c924d618e441585cd049a4ce2064c1e9012e04846828ffb113a4d3c680936b0192053c27c933923ae0aba0f4c097024234147fd840923ca0326090936b055a49944639338812f025c06481e9045b1d8430341e9812e032434b83b10c5e1c1c0f4822d22e62ef447d80cf01a207b449984e50edd08b67fd82a71a0a3a3436441e98192025c38387470c5e13dc2e485c70d2e0ec412f85e705a215c442882ab25b20abc21f8279001e47a406e809d0a0a08b44ae40c98192025c0f4825b22e6181a0f4c0c90232025c1e381170e8e11740f492050c6a4c3c9308c271106233e59492e7167507a60648119012e0f1c31788cf177a25ac35a88fb081a3c8427281e891f717243a38ad512b9233e04b80c90c5e0b1635a874704be4c1441386790bce21420bcc2c51c690326064817904b6181c04b48b596522cec0c28b1c8c0f1d1c00a8a450c6a1afc30380d282f303240bc82a712c2500c790897a82f303248ef91e50c5e096c04b8747129e05e2459c58f21f522be75082bd1ed503260648ffa907f00dc46780e8819311cc31e825f012e1d1c2828361107e3a3411688af240a18d406485cd04a224ba457c7470c5e172435a940312b920fe1b08505012e1d1c12f80150226046c8de91e5128a22cc99c93a1115d0d866568d890586340a173c2e728360372162c42b21190aee2a98d5882f30aac1548555001e037204bc36102f2025c1629269107e0464a0182bb009629148b885530e4e4dec180910d11f60a04963807485770b149348179107e45c42a9827f012e0d8422e88b5178a0aea472d3d112910aee7f190190576402a45ac373178a4614495483f858a025c522817906c2500c1538e8d0d920a9c746830723a222144bd42c5812e1c9c0bc825b058a45c40258119022202c436685530aaa0abc06d920523ca070486b88e4858b500c1628361012e29140bc84731d1a0cc419983010b6647447c946c985f60cc2162c3611d1a)) (q (ReplayFast.packedGroup 6 0x8c442405393b6174c99c809f00fa0eb48ce933b02e20e3438788ab07b23fec006805316062b846ab405389f2127c4928052936726cc5be4a9f88824de46e54a6386860cdc5314a97952e4b347634a97884e2a5a54dd433264d2a5e2158ebc952b29ac81890571e6a0f74803447388e6144a546c50d094d2a2e1b28e0105f1267e9208bcf221d1f0e34b87c287730ee44cf4a7f970e292c1a18b0094d70a3c530cfb91f7e3c741ee8fca947f15742aa85ce9463188480b4a1fa64e18f21dcc3b916ca0cf452046d786321b5c18a414b88ba052a50acb9d08e22e7a507d0291e5212cc80e4a0d94622c3c19c8b2a9313262459c4a0ba0363c9c259900c87170e2c56b49fb870a2f924f5c9eb13f60a3c72449fb9e3a3efc2578fc493d7403479384af20290cae195924e909f213c80942dd95ce01b457080f105b9276e032809e939b085c0ff48278e8e209a456c38111590226258808882bf091c0af475d807a1d7244bc559112d0f7625983dc90e72a6c4394781937e1e02411c8231abd1f9e3f38d5e92b31cd44ac414f8766053a4e0c18d27a11f2e01f87ca937f4af400949bd8a1212f42aa841d003e155c253436984da0da22b7c7350add0d7e258835e84e70e0413947c3a62e1f0a4dcc4b926a526de22b82f4934f27245c4439987322f2419f8c1a83c72f1420681e315e926965a38b4b0e7a2a724c4cbb3181622045e9493780820a6c06a410d862a043418c429b801e0a6a0f4c1e9126d25f62ac87b511f125de4bb825d065910be2178ec724b23b02217c42f205a25d6219904a885f10c4217903290f321e4809495d868e2a5a49ec017050107a60f483430692309249bcb2f169e0d1c51a492589f24fc424b48c7989a22965438347182d21e680c842d2019218e5ea8a810672304242ecb4916222cb2420c14101d1208e0ee828d18e91f9e0ee82871a051d6e6c48727886632b234fc5590f61156e54c8b41070a2ca22a0c7470d7d14ee73584331cd90f6699c90a1013a13e41db82d32076073a1aec3d906b9144e4be8a7888e7249451d43d9958a0e141bb8b2686bb2a9454a8a96867715942f386a304390cd61bb8bf886670ccc71684271c610cce21984291cf50b165ca8b7d06762d9a137c7870439040e8d28e53251101ee08d811301d100563a3801480cb019457a8103049a0cd4162835d134a01ec2d48473221a09bc4488de284df307c1268075029e0a0203dc33502060b141ae89a5280609bc12683d9033a019430c89a70636156c0c68333221a127c38787170a7601ec278816301da17ac9484473858a09bc19a8103049a4b54401800d002e03bc934929101b626fc8e542c5866a040c12682c5158211cc522818d221a0c041984473866a040c12682bb24d21834078929122e232d40258472857709fc15d827c88e726fc06d42c5820601948f29403148a4a0c0f1426f8206093413784730b8e0b14306862f242d0b1619a810308e6144c93480f1058a4a42289c4730b8e1724137825d04da07743a383350206307c35a821d0daa0ba48e8824d24f203bc03a8891108111ce137825d0c0d0fae306926086bb45cc8ba8e8d009e474219ac103049a024c04a835d0e860cd41f5825d15ce24f42cd92d524d203c4191863910ba1ac49b543eb80ca09bc23983ad07d511ce1ae8043066a040c049826f26d61d6c8808d0506ba1d0c04a80650c72045c08988c3038e3b3c6fe82870fce3f242198fbe866b0d743a18335127a18d21aec103012a024c126835d0a2611cc2cd936b25aa49a4078885d064511ce1ae8ae704ba040c04a809308e606342a0926901e2053c05c880f0e1606f40e78141148a0cc22a0c103035a11cc0c6824d012602541ae8ae704ba150408b81131046203c43185268a8311cc1ae825d25021574081855312ea06341268093012a2b9c2a08323118e05044524541a5021a7c12e80ed0f8511ce1ae8103035211ca289c35d127a2b9c081809501261d1c28985c70b364b5460f9269029e13dc2f3885c8a271d1c31a447395ce040c04a8093050609f42ae926910ba053a1aec26f00ca500c1ae83eb8762269c6af435da806479403281e3020606a40d6826f066a1d6c68287bb06661624444811310460c6219ac26f020602540498065280618dc6ab81170226096c7eb80dd0e4e29142aa9283134e3b3c0e388c284df040c3e0941123ca01940f1cb6716b622045be40bb817610620bfcb6b170222045ae410383c6010c081817f08e626da116c0750501040e0bf810303c61d0c13783b1045a13e43508199043a0a9449986d103de24da116c26f020608b47468927066508b60f18043131105fe0f1874302fd078ea0181e308ba01944e041e3a8060cd4090810300ca08b430483eb06ba2e545cb8b9116fa078c55543eb866a08b40328637024245cc305895c866b040c137822d1742008a116c9b910f218c499d89b9020621e49b591f50c6209bc1d8822d022245cc19a91cb0b12144c934827910a20fac7af45139372040c43c826f0c6247d49b5822d22e60cd48e58589076249e400681950a82224476f8318866b0ec427c86a10332087419a89330a261b7a116c065020621e422e89891d1a11cc13789bd124e0cd411649bd8b66008a4d0c0cf01a200a24c4c9b9020609bc43c84731ca6008a43cc879020601944d089889373) (ReplayFast.packedGroup 6 0x78a488c9112505078e08a81e302d625e20f1c1e3085d22263dd8bc483c704541d3911926d633ec08a9221074e4464444928303c51c863b691b6816b02d439048eba4ca242229dc8eb0a76286a475c38111d5234646889b28a2b137428a49e181c622b24bcc06501b210ba0d2caef15e22be457e81a515f52586032928d0c69092e8c29206822b092c08a88f580ca004c30346df888a03a232ec8f513f118665278b7117150ce619c8a488a770e0c512449b86ce1b7a225c44b0a410ce65c2833916d908c6555837f16e9045612581150256089c1d885c7042e087c24f893b0e8e1a5c4d885c900ca004c178883b0f0e0e9458a8638822b04541258065002608c424d845d0c5e1ad433c88270c3225e429d865c87bb2d3c530828d07b914ee1b9896907721d847fd91a3103e14ec227896103424b9c51649798c32092c0328013093618bc33c86b5104e08c432e89690ec225ec531465d84960194009849b0c5e19e435a88270d761d1c32e46198496186424d4661874a456a30cc065002618bc35a88270cf21aec3a38e830cb9126e11882ab9e4221e2118c24b0e8e0194a029163249a1e441b9838d0462086435a86bb2232126c317821d0d821d8415589e1103e0bec30c86610eb22b945a783dd9cce39541ee8e368cc311748d18aad089e068451a927d14751866032897b0c310aae032917303a60aac572449b84961d1c8b1821922321aeca02838d0f2249342e48065002618e488d938b0f0e25e44f082fb093619824f0c06503a63fec5724979817e45cc0e989e113be151a482c2432369197632e9175103e0044482465d8cba2d5219fc33f15e9255e056895685572b0c7fd424b84960aac19584f9280a127c55c8883060e25e23d0ce5f1ef241243d0902c92f30bec1848a94889f3cdc79282bd1d110aae12580650656292c9b584f9280a0e3424f844f15720aac0e9897922e6468a29dc2a705f60c24556424b849614ec31b918508ba481a29dc53b1dc118663ac8e5685a34c1416888508a77092c032936b22e6186457a840d19f64bf44ef920684971d2c8b182192232092c03280d914b201943ac853b1c4d29664bd88ab161525e64bc808514b2471a4bcca0712f2273a57bc43f0a9e0c4a4f0caff13b22bdc549931b1609105e9948489082d083e57c8b4b165a2d1c4f0820f168529e657992e715fd299626384c506310dd61ba8a7906fa29925b2c01728492d762f580d496ab0c4468d8318969f396c1468fbe90e718344394b45801a100a580cc11068a31124f1c58b27e5072e73e81ca93bf277c5a289e294c71d641dc8e5680eb006403a4a4b94962bd24d7c9af15e9144e71e8b0088e7144c5318472969b0bec89346df8bce1b7a5a4c36904591f7e3ef8ed2965707e406c4b27977a4bcc282422f9e66233a069c25f045e034a58cc06508ed2c5622d84769627169c49d4b1197ee30540c28c44961f490c93c4b0d85fa141219dc33b05552c0e30b910f01fa413a572caff13b22a4c5828af1252622c2525ca4306922e521abca4906ae292a56ac459149b03ec93c49259ef2397c1499012867f2494526833f147915c6250857093a3032c06389d0958f27742368b3a957b100c00b8abc95732ae45174ac5867a0d245ec4ac380ca036255ec0651902100a55ccb0d06822cfa55aca0301862b5a52cc33f14b12ac61c6940494db16a4a0f444f893e4464227888486eb0e0c1ba8a6c9433296419f8a8480eb005c0e78074942f28646b78a16955b468c1468a60955315e42bf9086845f178c2f3822e936f04f417c436586ca073a4b3ce6505263dfa33bcf5f10a119c633b85490ce110164db84048b83326c0ab44938be608fc39b85c1070e124c4b388370d521c149924aa180ea49e252dc46514b52a7e2ff9382952f03c49324a7f8bea2d521e2c2510e920f12538c4c50a5528561ae8aad14e216fc50a8beb06fe30aa53acc150b7e304a539cb4116520de458e4a7186ba2ab42df8c068bdf2ff42f74a1f88ca511a50acc07159d273610f89cc8047008c1d88115875a3c846af4023813e008c08a92c1076e010496348fb91f63f22506c961146e119450649ed99aa363c3ae8d5a83eb07d40f680e893cb0ec409e9306924b3a5419e8b6e908300f4905413d827a2102485c7230e2a1afa348caf5172a16fc5c9464b8c961594a0945e9870a4b9a2f0c3a50839007654b801c8b2b1d0435f43d994e229d42328a72874b178448543258a122aca169c50909450ace5a6846d08d6279208dc6151de1027650a89ec80473c140114053943e22aa011c09f085e046c01183c71dc2014c022809d1be601ac0958f2080a74ce42178a97003a2a7c770809f0236008c1e389db00a61af451f86b508361074221914d133e0aa47fd83b90a1e13da029ca97003a3b8404f842f0236008c1e389db0b2a014c2ae85e10bd249b47fd9281077229fc6ab80990d2e4dec1768b050be20aca029d339153e027c08d83c721423ce420d841d0d22110c18582d315ce014c35c8681229a13cc28a899f062e2b82169c691237e0e9445585711ff64e1c1dc4053878e027c03691a900a60b747af8bce80a71b5c19281c318d9008e0298a971dc20074022809d00de027c99c80dd0aaa107481d802309f24d2c1694053885e2a5c770801d26722a7c04f811b08ba008c02993428047))) (q (q (ReplayFast.packedGroup 6 0x206c248856d121910960b180bf09860674339810f09de109418482fb178a1986793900d0cc23ff2212c4c304e20254049824d00ca13bc46181a90ba610948de8eb71aae24245e2840d15e910962af8563021a1a14212467382c6093403283a723a22ccc0c5867304b6012c40980b101661bdc06e85531e5a288c90046f78e32010c4b9467389de0e9c1b9920100ca174c22e8ac11255118677f8e46839344cc11741c784e225220b1c1c9044e071c2ac80ef01da058c8e88113098610ba0e4c06509de4a442e981a9035a071c2ac84c3049a07241d8880f08c20fb418980b909cb0a9c34890311d8a10cc82a4461838e29920e4c06509de4a442e98095038e1564049870b035206b412693430246053c22e846107da0374189855705f204f40a081a51ac619cc0e444618ba60f766ab822e846308c41ee8add06fa2afa118c231172d087e10f8261865a0cc42d89216843f09844a641c795de071c26181a910ba01ec21741c79a02087c27580651bc61184111822104b6203c04a809308ea037411085530aaa4d740e3885f0a4d095e12b844f09ca159c7fe4461843e0934111822108c205c448480651bc613bc2e983c31ff6261449444619bc6087c111822100ca0dcc12684ef0ba6340422e89b3101e071423a84eb012a024c4b68425105e3fec342846114f21bdc48a8d57064e1b7a4d9c25f0ada26ca288cb0715322cf459d82dd15e902ee28880ba82f305e46f847578b061d5a57bc8c9240d2bbe1268aad80ca2ab40904ae58b262d4a55acd5715e902e61d88323027a02e24e4c9c907060e0457649858ada24024b6c223044224244b6800b130a443a1b2c57b0aee15d47d940b981720d92464c8c926ee29d2556d3a9023928560a5822e919331142df8c42915f3ba445788c91dd10b762ff878a83930ebc6b18a151b05053e57091bd05ba053c2ae8962838b07240e24a8b9ce639c42158e28853f412414f903694c703640fb88b694c30e0c9554a5da0923de414a901294b31c7c88849f19f9e39a41489064935329745e549798ed2001c04645398b3614e2308c25f0c210fe678783f8882f18f420b492181722a2a2f1c73324e500562b1801485ab178c16a413984c204e248bc01300ca245a35bcd510d6d239e1d788e68d631ac4a08464f849a26a2173c44105cd14e64b285388c2318449d042f384c20bca1f8c29707e115462c4864e820b154408289208f0325e480e436798320d9c1478f1e88d327c48be89ef08d22e6225dc4bb0f01292e0618eb8820b11c40824a49a6fe036496782f885ab0b54932469b8abe1a6c9bd45f98bf2185488845618ac240824e9c24313a500867c4802120d528ee3d684550c26100a516c06d06a52516852910f128903ee22b82f501f50326110845901910ffe61b85bf18710fe6009936d07f101d603a828082d305a407c80fd07fd288e08893408b83170404649fb896640b24e8d0db08de11ac50142d985b20bd24c4d2410016443a4bec54b12fa14aa489c1eb1225234e469846b186125e6256902281f7115422980fb1e191e0626d84a485b349042d987811efa0b624b4c221043207fa4accf7920920a5c72f43358bf24442104c209066a27ec1a7837f0411253e6098c4b070a2b624a2c2f504fa4984038845a8e772564398873b18b9228e07b88a28dbf04f432b41f390ca1b7a0f5c1f303d603a24a0c5d723650cd619a8c16923b16fc8af456f8b7e15ba489c00d238523ae5a39377165922d606281068403080499a4899868a288a0afc279031a057c8db445f8bca43b21eec37b070e2fe21b3cf15058f429c7ac84ad1e8d063e2f3836708be195a08ac18f022a23d20d2c011003e328406e4115831e1aec08a84ef09da1d1ca0883dd0c5e48840d2881f22ea0e9c4b28011223225045598988834b04541ee862f058e063c27784ed2822074c0d2488986c229e20d2c6b500ca004c41385c90b8e069433c885d8eb635920d2c6d5034a3fec28289690ec10f7621782c7831e1ad408a8065002645cc163845d0c5e48840e98827067722d457a42c7831e45cc3a3806503a618e488d913d15ea277c9878546849724747728eea831f0cec0c78115058e0cec1ee845d031e092a3ddc39910b90b1e52282c68d57090c44c46a38cba4b9c55a463193a22bd223bcbef186a061460543dd831e18da19dd2210229078e39b8e4f0e6e1aaa0c7c3dd022a48844e0818f058a063c1ee8065022a078c318862f08ee0dcc910845d131d063e08a83dd27a208a40f186310c5e27040c4806502d6063c23b83930cae089c88c833b244206745e2840d1ffa3c9c80683090cc3159c80d4477a7a2063c1148247043e2c4c0b582271382229c57b84770d462f9c22d851b0cc10f761ee8889022a48840b0816f10e62b0c3dd830705fa46349b582c5034e06ac7fd836111d51eee3dd83dd022a222491082c5231a0c040e98af48f772b0c1ee811502c205bc4398889244201943dd8b2687bb078c444811508ba18c491083a722322b0c4a2891306120bec1ee894e922704540f1845d0c62488444483a722322b0c4a287bb8b1a1eec2e882c512260a9a4a2c96503a64dac4bc8373128a162418a922313673fec53c49458f76174416284a1128a3fea4bcc50506320b142c487ba91132b0c77041e383c6163408a8979244222224bcced122e6) (ReplayFast.packedGroup 6 0x208c0498095017201ec06480df01da03c43e187c115ea2df45c98b9116b645745b3407b817201ec41181ad012a024c0ce8065019203b407880f3021e1f040918d0507da3f5c9be87c30aaa07248f19265054e465c17d8a6b04ad048e05c882301921f040d4824d021e03cc078807b012a024c0328123027a28fc9328ffa827b355c0e4412381e2087c13e40c9817213b403d8823035a06a404a8093049a1f04091814f04b634141f68fd726fa1c2c443890b0aa6155442888c30bd64d74936878f0192485c09e86f7152a213a0a7c07b049a048c05f8823035a06a404a8163029e2c8c0e3414f829e0974339414f904606b403d824d024602fc05c88db04e2230c0d981a90bd61f0404a80930e161e3c31f814f1aae1442086c3ff167102e603288230ba601ec0d4816309e2043405c89290d21043604a824d04ba043407887b10c662b849e58260821b2b9c12e8093101e043414190a50abe16c40c284e6821b2b9c12e8163049a449c472813d0c9e224a05cc07b104606b40d480b904b60fb47eb937d0aae04349a182fb071a06949a1837326620eb403285d302c6232c0c280bf15661e341ff8a95202d0436411807b01723f5c08681a5821e10ba086c82300f602e49be85571fae0fb412d8163037a13c403281ad03520934091810d1566136c0c2925d277e357c4cd81c8821b174c3dd8b3907fe405a05cc0650ba6355c05c9331021a03cc2b6410d904602e49a1837326620eb403285d31aae01ec46588c3017e06cc41740b982c606f405c8bc51abd02e603285d31aae02e407981c88173019441185d31aae01ec1268123118602fc0d9851080f7208c0d680950126058c126845d022601ec12d8d0507da3f5c06e870b0aae02e427687c11216246c5598477084902e641181a901722b9c47340b98172208c03d8d0504b6044c0d481630d220eb4998880f0a4902e6411809500f603742a9825b022606a40b1824d09e2043457391e325020714407912701724902086c823012a01ec06e85570126044c12d870b1fae0fb422e81ad0352058c03281bd021a0eb49988171030a2acc0d2410d82c6208c04a807b01ba155c049811304b61c2c7eb83ed1a0a11740d681a900ca0434559818503ba360c6af828f045d06160b1824d101e26aa086c7bb030a232480b407b9046044c22e81ad035202540498163049a01941ee8b230ba61aec2b4889509da16cc03d825d15ce1c2c48d8ab3084901ee22e8163282201ec1d78cd51aca363c259842480f7043403d45b380ca15a42e9811706c201ec08687450d610f76411811303520254049816307ba1f042de890304ba2b9c2d949038226355c4808af315262bfc3858f9a8d631ac47fd45bd9046045c1b085bd0352044c0b185b2830b2d1c5968185163d0f7641183dd12060eb457386909207208c1ee81a9156a239e089816311cd1a46032869102c606f41629016838b01ec089816303890f760b18929104606a408b836102c6044c1ee88e784ba16ce407852287bb11741ee41c584ba16cc0e2880f029e2396a00912690470934577890310462bbc12688e704b6012c21d917122e64ad44858553121a069c472490d80ca474440d8f2d0166288a473c16315de4a8c088882309da0934032890d0d7615a4495892f034e4ccc23a88e7273524be0b1824d12ca4744886891b03164b540e98ab315f124ae577824d125601240d3939b129202c44b5492b9046243422e87c1049a4744886818b25aa074c117490d9582117441187c1045d239e62d80b3274e116a411c24d121a208c092936701da03bc4974823921a058c126882311ce4d0a411c90910462bbc486804b02c609344aa8be6921b24340b18929a66214aa486caef049a2434481c12512064d9c1d380491291243603285d31582242622e822e91cf0c1c5f348db82c64a8a1b1c24d023a03bc0768e8d06c5217e0e68bce844b1bd43788224905f2cec5a0873d1531204e5e1911e8f1b269458f81b5153915b653f856c8def019407f8a148adb2a6459e8b37167608e450f452798264b9c621442596ee06220dec49f282213c20d2cbb317de30dc6b78c3a83132e749738b8082db0b149164163884a02fc0c4809302c605b426181a90a4e15640de890f13421ffc0d24527884a07f40b1442582c6130c126851b084a340444e8123269e31b407684191da9109603284ef0ba6109428bc25f04b63fec4c244258312044c0b184c3037a217446142e193da35920d2c4b5028d06260b18aef019e03440b6856c82c70934032816303120ec40c685eb084a024c04a810f022e13bc2e982e104b600a4473813d034a0cc452c82608a232bd454c8b3b14722ca2170c163084a043c04a80930312063412683b10bd60b8412e88db00510b8618d824d033a27946ab82e10f1d10960b993b9031306240b184252686043c04a80930ab213bc3858bc5155e402a212c163031215640b9933311b62ccc1268a65009610ec06e88130626155c05882f909121e34293418982e609342128163031202541d686f6831313bc8e8818b03122ccc12684eb084a0eb40b18065073605c4417825b0096204c05985d3127203742a985571e5a149c28b87191446114c46985110dfe3934840482f849a10940b884ef16660eb403285d31272220c288c0650a211bde0d489488ce7355c486456d80ca)) (q (ReplayFast.packedGroup 6 0x9da295c1fd0a55114e4de84bd21fe003c008864a84c71e34131880f1b1a4104213842b101e3b9c229878d10364414748481b89862b4c97686eb1eaa001421285571c5e3c1c0088f01087246bc43884d509b61e74776874f27a5203e82084271df240c23c7c03b10d247644bc87a4826b04d44a1478d8f1a1e3a3e1c51f0a3a433a3c7d041084e40c23c6d0410856109c77c90f915a514ae37c8a708a4704dc295852309f6122c3a08915111d04de2628a710dea1bc4245821c826b04dc09a936c88a7114c21888f688a7114c77d40f781ee485a312c5590c491c362bc9136831f1c340c7414182822482137c065002609b40ee874304dd1c6e1ed8b30848b091456f807b13a517e64df85f88397169c0e5418f8e32063a29dc53b13691ba6513807b13b11a669a28be4837b0c9c0de4693847e46d205ac0b5055918ee03289fc8c2711945e345c195ee405a28ac07b0a29129e25387370e723042253cc450e7e30521f4c9ad261102de9b085090aca02dc2538c9907d114e6220842487f302cc009804107f201ac3b688e088ab01b404d4453885642e2035d3cf26d201a403588e0882f089c1988930882b475c242832e872f154c14042838e8e252a132c95d154505ee22d842481b707e402480db01b2007c03d84c702f507fe14891090d3107ae0d684fa83934b6c2c486530f0d070603d8065267d062e4788e8d039103de0788512806f05ac12383af038200dc212818b118603dc6ef932c831713bc01b807b08fe1d1c0c581150dd648f4446418ba36e062c01b842500f611fc305824709de443414187470d26237201bc4ef048e07ac20a81ff0a421b742768037252a014c8fd41ff83820e5c28e92cf03fe0dbc132441589de13b40e083af048e105429087410da6263220ac1eb09da070412383af1276184c03d84ef006e004c36e929527fe0f5c20a84210eda0e4c996837180960c6201bc1c1094a39bc25283af0c761484284837108ae099449d80370aba499451d426588a60b5422a41eb89de13b413284a5072607aa132c07b13fa099427781c1075e091c3528539107e0e4c0ff84171df24a5429092cf123e0a7a29cc393044e07041d7824700f607fc5318041074d0996277923d0382091c1d784ed16261aec1a7807b033a1a9429c932713fa3cc4826902d0b0612cc01e826506be400c25290468a731af4277923d0382091c1d784ed16261aec0e885390b82341403d819d0dd227f488d89d08dd33cc4826902d1ef2025c434911d27d1170603d819d022a274479890372026397c826902d1f8600bc02f84b3051a17022a1c4ef00f627fc61a8905107a1fac2a187c118151a9e03d85aa8043008483846258e364682226c2830abe26da1becd6f005617cc39a85ff06fa1b1c31286a7089918963638735154e215c43d86250d521ba21ecc07b00ca0f623bac2f10d350ba62f38f2d05d21b5408989768ebf190467f47458ab2260a391c3190622012459581f900f62fa238ac5ab0b52074a385c07b0356069c5ae46fb89661d7a37bc58d10fd1b3e14989508d3f0a5c37681a10d3d1ac62e991cb0229099e2c280310526099a34fd141011d10f63d791371a2249bc21e83f4850f0a1c6a4469180da19ce020809a8a5315ec14b8529196d193e363837f1f2d153e2c486bb098a153ca04463f88fe2cc2319c5ff2531183e0bb84fa8bef1c3c46f45718dea1bc433e860e8a9f1bd4378854f0ae117ae04f81148b8b06b401145c3a4c2200c31a45bd87ca0f9c2a98b448b67162c43f45b18082045c29b4135826a24ca2d5c023158115b63a592048aa3126c0228e768a4b01ec23f429f94ba0a7a28bc20d2625145601181208a2701ec01181248a230eb41d8888489cf0c74150449b80f6008a248c5890d9d11d687a81068897019490f4017802e003c04dc02300f6026a212cb1908e90ffe35d855084031dd410043dd8022006404d4363805e17021abd0a5128a145427341df846a03140ef424d8bee093208ece8d023a03c432c433394fe144a170cdd5206507260b2817503910ad65c9846b1721095e4e48c2b070e2b3a126c5f5185107b60f69048843f108c7bb41ed9ef2397c2e19036838b270c5c441b9856a22bc8bc81b8834b0194469416380f601941ab413d89be246a089c43f09360872086d3551715025642685c480f701ec0b5811300f6088c04a88f9017e07440b192a304e21ffc21d82e0812b044c38a872302c6071404a810d017e0694976813d12e21afa086c1c506e6044c1d6816300ca227466a845d021a1f9c444410d8e2a1c8c68283ed26021afc6c78d65096604320e2c113045247420d2c309255e09c2089c07b02d601ec08980cf01a206942ac890f10350696089807b03da257c03d8113034a033c06880650922206a089c1a5038a058c591842f034a01ec0328491038a044c4ce41c580ca06942488362834b01ec0d281c5021e243c2ac81ed118507160d281c5085e0694089807b0a2e26720e2c16325d9069603d81c502d606920e2c1c500f605ac9e881fd112d07ae737844a839307ec34f81ea838f1c4438c86fa838b01ec03293a91b6106961d3920082ff05fc57c41858b56100a0a7c333151504f66af812387620eb45e2410d8ba60ec41d6810d0f7636f2064d01320920a3c7e140b98ab6233a049ca9915b616fc56c407b80ca) (ReplayFast.packedGroup 6 0x1ec1ee887303b901a60d88ae503620114011814101ba155410f8a21035a0c040d781a9016a07cc03488e3025623a4277817f0a8607fa034c0090282087c0d88023035e011406e8555035202d4034807b116e13920f9c4ab04022aca0d6c1b1004605040d681f2843f0c1c17d81f28437002403d81af0a6d07fe5dd8c1d11022f7a0eec1b1004601ec23e90dd019105061f681b080d300240a081dd03620114011807b165607cc04d80690c6e39dc5229283171e1b340d788c303fe26dc2b2842510ca51020ffd1fb1e1d07760d8802300f6050452292831656004c0ce83030c0e07740ff900d1e4e3ff45548f2283ff06c40119221178905060d8804502821714a1381f38362008c0ce8a950cc107760d88023035a07cc0ee865313d507ce54a8a0a83bb00240d88045004601ec1ee809b00d2509c46184ab151a0d9a0a0c0090362011404d80690606008c91088c3127e29148aa814105f60a9c1628ee08397002400e81f3085d06c60d8918505320a347e341b19c96398c1479184832312d4a0941678c164c9c56a41398b162b3205ac0090169048e30581cb287d040e2cf81fe81db03b412d804b0f62088411382fb028e24d417d80ed04b6012c3d8805d0222089c110807b0206048c1dc88788247051c03d87070931040e17d80f10222089c10c826081db096c02587b102ca4e32031d0490b3a40da02ec05d00c603c402580ef072e0372031c05d0096509c02e825b00961ec40c88063021e044403d80ff01da15cc2c9858d0206048c55c84fb02ce2a52091ce572032405c7dd878d2019040e03d8707055503b68b8805c80c701747eb80f101da089c10c80ef00ba012c18182f305f6096c3d88145027204a407981111566018c5d982a917de0a747f28fe71fe23c941bd857f1081018e00489490a362e0a02ec0f101da019408182d5152e3cac02e80090245017608180f1115604445c6806301e2043c08188ab022201747328e5f08463972031c5810af6415202ec103152e1574088821900c607740d8805d01ee3f220d8c1b100c5077608880ff043607745f88fc2843700c407f8621105603c445581dd08463f020eeca970aba086407b406381da03c408780ef0206018c54b855d022208640ee805d01ee3f1a031c0631105077607f9142836303fc14b91428207043c07980f10222086407f8547130e040c3d981b101ee0bd42ae887700be07740188297079e022c31087630e9e32ac876904283bb06c4088821901ee15742a380f301da3dfc211841b1eed06c608789870222151c08187b3177a019407f888311f609542cf81b11efe3d9421686210aea36542ee892d1232245c4158847009a1e6c3d8802f1e160bf409d8f6d0c9a3dea0d8c0ff0af62fc2081c009021e261c088854701e603c407682190442019407f8aa111f60174081887703620774018828901161d8c3a783f31fd60adc82141dd843e3dfa0d8c00908be106c9d581238cf2172a05fc44b08fd00fe9f985571a4d00266af803f1b0602fc0048fd7007e360c0918d8f00121ef466a86a503ba340c3f3858510d21e743d187bf10a61d7c6be933d099e356a091c03f1b061aec09140bf817e0024114821b220206c428840bf8f7a002201fc00903ba08a41d7821b04460eb42db828f017e356c01f827105fe358c98f835d0cfa14445d381b084e316dc05f8d5b007e335499e8d7d0012363c2bb86a90ebe21ac3d386ed1fae340a01fc3b1075a036c180830506c200fa05fc009017e134c0ee831d051e16dc1d88d8f12161aa458b40bf83ba0c74171800919aa09c405f8d8f0b6a12ac980831484e333540ee828f04e102fe5d3800983ba0ebc1d88d65017e357c14784470ffe32b40048d5b01b64c1418e8cd51a9a10446c783091ac60d444bf8b6284e308a410d83b118ea06c451440bf84e2358c1d783b310ba02fc95987ff12fe07741d783b11a9a356c1a88d5f063a2d8a138c2771b06359466a803d088e32b43ff8271260a356c1848d4d1b1e34144b88d5f0b0612cc9688a5118e9111e6b280bf0eb509de6c48d6501b61c9a01fc90b058900260ee859f1aca1ffc0048d0304e200fc43380db0f3a332c65990fd063a09da208c4b30b69025602e80330af2167c04a40098012036c13843fb80ca17aa1e5c12f02a508963298d26804f13142128447004e13c427986bb0d7218d42924027884a111c29c84c509b6138c2708225004e0f2c73a86bb07f645dc1eb8b8f08fd0fee262871d093a14021e5c4c50a72136c212844709c2089401383fb08921bac03d847f11aa1c749b885010df2045403d8c9511f202fc2a88270844b08942a543698de21bd41b443a984ba1e1c306869b07d50d6e26d8e1085971aa414c87ae84b306845d640e789b6039a053c57d0c8600bc3ab86fb23021b9437187ef014e1fc2119c04b26a1084e25a80b681cf12d4169801f0821029e3ae856704661efc6dc81b51b5e190c0978259096600f41e580e706b617743cd80a70f2a16642ed40a780b2029c3a640e78d1a0ea40c1812f04b200f41e587d30fae1f443e4886f04262114654907d01ce166430e85d905961812409c131102520be0ed8ec09047003c8ba47958f2a21d483e47578eae00d240dd34913a91e3601985f51055192e788883510de1cdc874868d280e460a150cbd7019a2fd213bc2a1000e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c2167c6eb007104062118d42804f009c01cc039195e3be408041d7816602c418f41019ace040435681d7026b01240fc84c7074a04d20ebc1010d5a075c109c041022e0b3a0ebc6ad1b2214cc29784472476075c2248539187a10fc26d84271c25075e6c8844724761ab422981d7042633c20ebc4b30df6075c22f87ee88a73644223923b08a612cc37d8d8b0fde12d422fc74f0362323a229ccf9084e33aa224cd9119ce37a46f784b303ae109c6f24447806600f463343ad822e0eb4222842483af14c429784b50a12314a080ccaf007300e430181010bfa10ac3008453086619d2080c4330a0619d201cc0390866364401c845f1ace04047eb84810a6a441422984bd088e33ac91e83e525da0f9c0eb8dfb0aae3224008879d235e1d3c68884db089104066b3845f020200e46c884691bf24fac40e87a7220a3f5c67581d71a2d11a66b3845f020200e46c8941d08e2130c299923d25da00147078469191d11c67eb88010ffa1e9c40c93eb088e075c8828cf088bf10ac01c41018202359c2198038889b14d42998fb0820312ac6c8803902021204980910515a648f42298f551e0a155c00891af09b611c422f844c88e310ac223445f8a6a075c215879d1bf63794a0b8c88820300e46c884ab26024414299845f0962347491e81d71eaa3c14707842b0f3a04046fc874f283a11a69378de888bf0014678444d885633aa01cc0391bba113425593011a4a14d4569923d1eaa3c1400285571c32004464b8e13235e020426d879d282e37ba226c0391bba14bc2618c34807300e46c88429247637fc709844b8a6214bc2848c3e8893114c6f244479a2e114c68e431f9aa602ac6e64255898e095418f84c109ba142c0c4443f8a6614bc91d93ef187904060808c8e884744c49b1421d808a11520d8c5350a664f4a07bc12725ce0932078c24900f6008c21180f101a2033c10e825b22e645c43b781b10aa603dc08882d4851f2a1c1a18c16843b03c406780d100f6008c211824914561c540e9825d01ee1dbc088828f03ea2654448831881e3108c03d802304923a346f1818b1b620874078843f145649e40e9443f8d920bec387871705a20cb2211d19d00f6008c12483b90846117402e442380f626a403d83b9083617d40118e650532189a20dc07b00ca2f3403d806506860cdc52f417f8a3205fa1ffc5c50d610e8e35483a31b590fe601d8fab04d10fce120903c83df01040f7822887af01ec009844900de050218acd0506290176090805d02490f3e2f9938286b306d41ac40b7810200c46904009801202da09bc009026d0ede00485228427002410943b3801226da1d8c00908990ba600482e8875f002446243ad80120fe20c5c009031501ae004806a874b0024385436b801216c21b3c0090a9d0d86004857086bb00241ff4185801206121abc00906ad0476004811c827b002409e41138012044a19dc00914c508b6004822c863f00244a042fd8012244a179c0090dbd0b5600488e0831f00240c742d180122d22159c0091541034e00480d2855700242f042a98012246a0fac00903e90a9e00483a48547002448a428f801224ca144c00911e509ee00488c284ef002449c427180120f5a130c0090cad095600485d68453002429b42238012414a10fc009220d087600484ca841f002421f420180120eda0c4c009043903a600480e882f311c4973410d80121d0c36884a0820b01bc339409da3ea502201bc0b100f6036404e80370d721acc33f861105a10276004807b0162035c020827504be03643da824716660e9c88384f080eb1f0434b861f282247a403d8013020a01d43a3809d021a4f1418183a70d7e17248ba8787001a1adc587410d820a01d404e83190d761d1c03d80130c3e19fc436409d80121a5c03a8747020a13bc8f4895b0c3e01ec009830502d61afc41d89e301b60dac1d2820902f101d6082941100f601d4036809d0b5234140868c950631043633f85ce813b1a5c185941100ea01b403d810509de19cc14d897c80eb01ec082869712b6270403a830b0412402c8128e5905320acc19d40758012041427791e909da1294a088485138201ec177869712b606342d486bb0dee16cc51f85cf0d7a0c640b781ab01b61e4c58680e912c6043403a888f041240a43c0809c821b267c19a847d21ba0c7c15f810d2041041600491e905fa1a5c0c686c905fe187c03d8013020a270436b859503120dac41d4189a82247a417f8697031a1b2417e810513821b5c27684ef094a16541b9895b00f616cc559809d13a211da082c00923d20bf434b818d0d920bfc1b9895b282201ec082859b0a8213bc27681af094a19640368a2d0ce62acc7fd809d813a0622082d1e905fa1a5c0c686c905fe256ca08807b04020c2c2a084ef09da129451681691566267c107810508fa2972100c21f09da080210fd4110d2e0b24036818d0d92256c03d8a3f0ce60a6c1578ffb248201ec2348a3f0ce60a6c23e82af0546412a100c6972202504413d806d23d20bf40c686c905fe0dcc30f807b00261d1c1e485c9107613dc33984ef0bce1b5458d94351ff611745598188821b2aac4e3810c83ff39940d08f3683e729d459441dd801219e20d6c63b11a504d6004813482ff262421241418012091c454412b89d2239205ac0230082086a034cd5700d24bf40d880450046) (ReplayFast.packedGroup 6 0x3f5c1cf867d0d0a0c0c45384f5224e221477040a7893a00a2000c001014d04ce00085d4821f00043cb410180022112077d0131e62018c72f903724aa32c46cc40dd85ae0b42058d10d031a010419d402981620e7c051801301ba03bc0b5824711f20c4c4538319256206fc28f87c3008a00a42fb88ed00de4c82077c0dd073e147c47684fa81bb02c41cf810101de147c06e40ef8a3e48f405880ee820305ac4538d05063103be21780a308fd03763a284fa81630e7c06e81f901620e7c05183130632147c3ed891f0a3a07dc98092cf01de0bcc1d987430aca456c31f40ef8146089c19d40b1814602c4113833b073e0372058c39f0162037602483708163028c00980b1073e030416a819903f2147c391831309ea03742c68329061503060c68140816309d4051c0a3015607f428f80d10ab2033c08882d5032e01ec27940ab849201ec0118aac8147145406880a30156440c59880cf0a3a1062055c0b101de028c05584010aa615748dd9429166102ae058810f0156030428f92a28183412481b902d1cbe03040789012818300cc2bc805f00f603fc6b8917909560302058c2490a25028e12480a2815709240d280a381e6144a048c60d0d36498408a408b830e1a8c44f8c1713f23424355883304164ba2035cc4714062b5c6088b910e6600e6456820b04e500ae25c8e10804f255c212400983ea0e82001c2d51e1d00060008091018e00e2000c001014600e4001800915223722004c001000637b42fd808b014600e4262813519ce01ac6f480090161000e013866501160b3c33a80ab0c5615ec316807d005625640518039020217f411281170d8604a40d0869f1fde03fc001410180d61b0c08089bb26e604ca08bc4b906b502460008d6c8117022c3348001004e320a045c001011617ec03786730145022e000808b0122028c1d680b19bca109c6f740af833a008a048c0910145022e0558001014600e40578ba70cea3724686806f011634544038ce31b521e9c3768dd8815f028c01c8a9118f902ae051843b0071024608b803b80760132035c4af27c6222a026c11700260134020806a811719d405181170026013402081d700d71db498883d70849013603793ce800707449b64001800235fc16780031acd00ee05680af075d000e01c84b90076000c02693530a6214bc03589950ba6043461f406b80063612026c0390d763612001c003009a01ac9b188010f4e00e425c86ad014602040048d17084e3492035d3630e9e211c40087dd0ed615e401d80390972028c384820704221c042998309061a0c0c0018447009a017c0358cdf1e52336c04882990d4a022c1fa870d26a603fc2b583470dc2247c1c4835119a501ae9b188010ed600e425c86ad01461e240048db3084e36fa026c03909721ab405180091912109c64b400381464d8c3a788470b6e1ab408b80030e1a186c23f403b807212e4356804d26c6201401d404d807216240518e190012203a01dc0390b221ab49b188010f4e00ec692804d089637fa026c0a30156355405880811bbe325a01dd36310021e9c01c85910146109c2258d170a5637141608db480071a4403440018146000402688b300710006001800103d6338a000c03b00064f8440e88170efe1fec2268d350a6a14cc09b8dd900d616740ce800107ed01ae29a8dd91a22008c63e403b800619d40518039095607ac0d8813105d6365c01d806b04e231f440087fd005e1e9c40c84950a9209a41818d0c84d30d74134403b800612ac0f581b101460bac6cb81310a6a14cc0ce807b063e34341ae83a5007609a41fc879d03a21d3c3fc881503ae1254988854d18fa017c1fb43a58b0237721aec039014614ac6e182c11bb90c7e181803885d7000c01c80a3095607ac0d8852b1b8604c43268133103a205c3e287a70ff60bac1a88d531bba09c403d891f1a1a00ec2c0913a84e319d405180390a6601ac63e926f1bb21aec73a406b822e01aa0f5c0030cea028c0f58133102e1fec2268d35063e09c463e431f807214d4299805f24de0fdc6ec8597132907ae01c83051b2d06c605180391a66338a001c003095e07ac09988170ff606c20f5ccd7014607ac01c4101820200e20f5c13502030c14322400380061fbc3a7881527c206c2001c5310a660404247848d000615241f04101902e1fec08081b1a6c6113401c81b1063e1aec6688ccf099a07aa18fc0a319ea19946a28271822e43820d8c44d036231bc18f813799a200e2080c8170ff611340d88039020204dc6498cd118dd04de08088170ff6113401c81370c9233443324137902e1fec22680a30d22351c21383ad1a75031e2c486bb247d028e0638caf0a5e031405180651405028e356847f0d5a109403d80a30d5a00e41388443026d031e051852f15ad028e9fb851b018e028c1ed8caf0a5e10a42198dff19f214242098c34818f031c138ccaf014610a42198dfe818f00e435685df088a1344a108289088609c2051c5330a5e30f40518039098a14bc01c82cf074a338c6578ad703b633146e140a3874a0b3c6718423195e00e4298852f004e30fc28e851b06ba37640518e7500f6280c0638b90814737249b188010f4e00e429784ed1b521bb4686924d0146218a211c0390dd619d21d2cd6709a600e218fd3630362324a099c64d02661252138c0390a6214bc61f93db0a1e)) (q (ReplayFast.packedGroup 6 0x11c82486ed0d521e8c429875f1f52411a064cae500df404c2e28f31205a01bc0319049008a095c80180c9209a104422a8fc281931714798806f205a018c022802300f606bc06484ab095e411c1ee87ab045103268169049007a06449e280c884af1714798806f205a018c12b83032099095e81685c51e6201bc8248063008a00f4259819108aa0322031c3db085e0f6c06d8a5d00c63cc2073c0e70e3509168168e5f0b6e00cc80980770321076626d813b0946143416984bb200641342db901310523f0c46c88a305121eb444384f4832340b40c88f310af235ac7bc901303b241341819003025e29dc691819d0046397a0ecc6a90ea90646816857907c235ac3f98f7910a60c041869003209a190c6cf901282bb12bc980902c823701bc05786bb0b1240b408d9046815f01bc057904c82373de42578d6b239609aa057d02d208e12bc0988e5f04b2404a037d02d007a01bc8238097209a160c08d86a5015e0d7a08dc06f208e025c826902d095e126c01e936b00460a6c0ce81af102613f420e8ed503de24da037c06f012f1aec08d85d280df341403780970d2210ba037cf79205a404c66e9037029226ec037879d0b5243f47e182450b42400c18d933506320e4c12b406f9ef240b44dd87a50efa265482684b300de411c011819d190a04a409790030cbe064438d406f815e0572031cf79205a26ec3d281d900de018a0ecd04920261da47bc81491cbe01340d0878908ce40dc7e184db01ce1012031cf79205a26ec3d1885303b241343ce874f04d212ac257904726be194c81b8063166210bc32385090166135420c843907dd09a66b5902c83b34124809902d1ef2161c354875f09660a7c823935f0f4101be82490131ef240b44dd87a310a6161c01e859700de413435483a3096619c42f8904a80df3de481681d900de008c04d819d0022057408b904683b341247bc902d13761e943fa8149053e1a946a184ab095e107c8238bff07a22cc20eac369083d023e1fa903680b7412472f81a1200604bc0a4902d1a46159c25784ab209a411c329805b0636023c07784d50c8e1c6a047c8d909b64dbc323845680b7400c097902d1a4606842b3904d095e411c1849021005e35d402c81530eee1de43df876505ca36640478561206e03fc073891f1da901660d0802f025e07640ea81db00b21d8c3b387bf0f9a0b941a6895306950166046808f00b2016c0874245863a40b44dd879d21fa1efc2d093c9206e33748234187848a061c5654257885e4974598424f8d7a1ad40df422d83ba1742112c497110903b607681248287050c95d42218c163d32109c019235d08467d682b71ff10016108821309860014828421389b612dc2de42118422130c95183e507ce00142a9800d0806136c7618005085640fca0e90468423130c95183e507ce00142a9800d0806136c2188ec2840f095c4d341f583020b7a0f8d243050107ae149901a832b13bc27691ae831f063c5d3901a831f198c109901b1e4e3f5c9768831096e4054011819d10fa3dba0bdd2b3023905de7eb86b082eb34c4127802282cb41643549054825b04ac03280130c0e04b2095c12b025b46ac195412b8046506408a85a900ca004c35a812d0b92008ca0c811500ca004c0b286bb0256034c0119419022a16a40ba8281045a00348ba81f1063105d603280130046506408a85a90b921d1c27b86d50d6a034c0148175041e044c17785f916364444001884305f601520bac0650d6a004c413874709ee008ca0c8115224e12144cf8425163505963c382f1075104ae0119419022a16a403280130d6a04ac096c27f07d629b49a381dd104e4c32095c0650d6a086410b85c90e8e008ca0c811500264f9c09584850e4a1e1c41d84f7054e05ec58d412b85e217243a385a900ca004c3c3883b09ee1b542f382d90255034e3078023283204542d4816504fe0fac536934701a6207c0ee818f025905960ba8023283204542d481650e8e1724032801300521a5c40f86bb02ee183419a81890daa044c0fd831082ef008ca0c811502ea16a40b2879302ee0a040ca82fc83af21540ee41858be629820a3cfcd0516417205fc577052e1e3a03bd0490532397a039d2210a4901368098e5f1e6240b43679046807711d48fe400391ea000c212401588b6443c5264003800618bc4ab92190b9200543a380650026077435a86d5037e262422d822104320dac1598114803f1afc47186971321000e06d80030e8e019427484ef017e121431a921907f5000e03292a30006007c00c936d009a321c3a38019030a062403280130022216400a80290c6a3cb42e48f8f0daa04540a3811305b1000e00192a30e8e01940098c87030a062401d80730b8e17248d28c5b1e5a04541ab82e905b101ce3a38003190e18d2001c06500ee01cc00141858e2e1a540c241bf83121b5415541bd9d0e19b478c41b1a0b20adc7f941a580ca00a406c414189663e0209bc06506a904d65218b9516ce43a45c8411b898a019435d899507ba02742d285a7021a3c5c99040b18a2e4cda053c06500261e1a051c2c905721852014c0a7023600a4342867d0cf60e7c09a80a3048e05ac18780b1149237ac0208be6823700a434286830cf60e7c09a80a30026029c37a86f102d6091c8ff89cd2562229c18782f9023606f40c441358052461c1f6830d0876) (ReplayFast.packedGroup 6 0x43e0328b2b0876043c18987190c1a4c3c561932900960cec0fb8275044e45c42ab8397076604540c68022821f0194741410d8b1a05da077c1b11f0100ce01983e081cf1cd448e40d38436008a04ac2910129032e2c69090816f089c05b40c985da1052063c01307d102fe12e815e816f085c09e40af85da0cb2054d35d090a0452052d1e113e6032c4eb409d8d56342410588b9106502461c382390be60f3c3828f96811f0e040bc408188ba06b49fa89d080cf11f40334077884a01be0d6801880cf437400c406388fe006202dc947136101669f38f2080a3126c00987470b8e17241ee809f0b8a1aec35a80510c5e08ac18a807504c1014600c85c70936027c27686b5053617243a3801308ba014430581bf0245014624d89fc809f311c2f68c16809b1834304860b127a4eaa024c45d13a250fc4fe403f8d76502201acb8700ca279a018c065056900be17a926108b1006e35c86f513710066026802b003640b401a804d095600ac00c8025209a12cc798802f009225d4760402f806a40b402684ab00560064012904d09663cc401f802f0d7a13b412a901315c61ea406981fb233a3f6c15f89ae805f00d4816804d095600ac00c91f528261c6a012c6bb132a027478b810d0ba50066026803f09be00d4255802b006200440948025003204ec0a281931e6200bc9b590e5205a12cc82681c906cd00fe02680350956129401f8129003204fc09d84f1005f01bc72f8f31005e400c01586bb27ce4134027901325aa3de449284e71f8500fe01a84ab009a1294015806f235e196c8fa856903ba006c04840318b4e136c7c783fd003246bc2ab865b23ea1b2c0ee402b806a00c4798802b007e41342598005205900fe0268117002222cc073902c805700c4824803500de397c01f804f00560a64809404f9e6200d482680af13f500ae01a8031007e01bc72f9049206e3cc401784ab009a35d42c8901301de06843c484d50ece00ac252877b0252400c0a983092042076c760805921a60c7402d8fc2807f3cc48248f790af6094c03789591cbe40dc02f83cd005e01342408d75010207b405b879d0f4a1e7c11d814d033e1d3c3b487530e9a10f407080a9014a043a018d049006a12ac026806f1cbe013c7bc89590062404c031902d00a200fc81b80bf0d5242b2027d049061a41342bb8035095601340378e5f2026013c81b80671246046c801404f809e096c82484ab03b20132033c30d209a190c82486a900de15dc72f90370596212c429866f060e01dc8104035809a00d4063893500ce3cc401a80c700a241247bc9013011e02fe459904c811f15ec026806f1cbe099c35487a30f3e214c3a98b250596400c25d903680ef1b9c825403580ce3cc40378e5f0f7a40b4019808f0d4a1aec826858300ee00d418087f30cce400a047c0671e621ef403b858d07fd01de816806f011d019e0378e5f00ce0684809406780de397c0648f790322413403380bf2091019e03b804d00de397c01780670ef603240a48159025e400c0ae84a509be249451984ed1a8223ac8e5849f0f7501de0648191209a3de40378e5f017e41242c58077205906460648f7900ce1dec0378e5f005e05640ab812f200624946b582ff205a4084548882e8193019c3bd806f1cbe00bc064830302b204bc80140c9809a01bc057824520921634064806f1cbe00bc82680af006a1fbc3a7824520921634816804d206e159c801815d094a29f426a84ed228a472c7e1415d896a013208dc4d50949019e03387f30f4601340378e5f1ef2046c82684b90ca605742c7808120921aec69685d30d0e00444ca810d1e2d05763e5902c82373de43d1806f124a21a2033c7f300de397c017804d00ce413449a8035806a40b2064c3df022a2b32057c9350099019e2c8806f0192013425c9300809b01bc02684ab00ce413426480af0b22032612290490d761ac2057c06f1cbe0134033904d099a3cc401784c9095602bc8248959032102be0268067209a1334264811b1e61019e0378e5f00ce02bc0ae8f78815f198c02684ab00de3f5c12280af2091019e3d287f50cc6013403380c9015f02bc2638f308193130c0264067809a12ac0378e5f2092222c261902c809b411c0378e5f009a413432080671ef200c42c280c91e6204c42588bab00ce3de4026904d00de397c0aec267202503260378e5f00ce3de4064904901020324824804d209a411c0378e5f0f4a1fd48828ce9205903260379047009a413403387bd205a12b4047cf7900ef24946b54067809a4134823806f00ee3cc4033902d095a091440f904880cf01dc0338f3080ef013403b9301015d01de026904d208e12c4037904926020912026d04700ee0134186815d1e610136809904700de3de4492804d1e62023c3de902d060a400c4dd879d0f7e4f2418e8cd11f85023e03184d3205901360378e5f1ef200c4492901302920684026923d20921bb43d2876907ea001481b4077811e411c0378e5f2026249403b828d061a1aec91e8fc31e6240b40d083030b2242441868f312026400c3268d0b06120c6ca028398811f023c79884d3205a35ac1868f78818f01bc1229048811f411c098806f1cbe00bc80981a102b21de43bd87650f46023c8248d23010240b49808f78811f01bc063808f1cbd01be037910100de2e9c82680c91ef216142e28f312026))) (q (q (ReplayFast.packedGroup 6 0x1945c988d12329039e0038aab08ba342441e87eb1a1e20dc42d80651726039c1bf919481cf01945c9845d15e22dcc12883c702e22de40738b5681e301ec16e8a5481bb01945758bbf00d63012068c64f1a1220cc8b39129057a1f62067c45d00f6024450b823f019e1c149e040cf88ba08fc1e740ab976a126c22e807b00ca35bc14e8a8918ae39441a081a109f22f8476b8f24814f21843828b91030a311a02bc45d00ca2e4c02b808787064b9a02bc0a725cd001e06e80f1233a015c48080ab019e03440888065172601ec01481f905aa05f40cb876f0c3217c403d833901e20744020849b010e29045238a3d1cca40cc79b868f15d2001a043c49b03fd015e06e802901e209240e880410936015c0c58393023a3fec8d183070612113c0d081c120660b840034057805203c4032833300ae467406e849b010e036c0ff4087808240cc24d8e6501ee097c06780d1022201ec01480f1049207441ba85ad0842065c04381f91e6d021e00384ab095e0aa48284007800e1fdc03280ff02ae222c3bc877b20aa1d943d1808713763f2437b8f7e80af467406e805701ef03dc0fe902681ef00a422e806501ed015e01480f100ca0ccc06780d1022201ec01480f1093639941b9855903a207e416a8f3703fe065c3b78375091225bc290819b0956015c1b140f181e2037622e80650052467480c812726ee093471d40b5816a406204ad0551cca3f2404a903281a7034c99880291211034e021849b00ca034c06e806903a6163456681dd1396208ca1240dd89d2010c33e8065090a03740ee86f70de6299206ec74102fe007a069c043005201ec1db40b780860a8a05ad05505323992020c04100f632f2020c6eb000a3be42128fd728320f6c24d845d00f6019405a914b221e101c02084fb09160c842ca872b0d4e0ccc21a880d10161fac41b853d146a2cbc5a88aff047a178a020c49b28323f5c05a8ef92296117403d806509d201044428af70fbe05b205ac4c3016a13547eb8ef90936441486886eb000a506422e807b01fe13ec1f383e502be003400785530aaa0ab4142888303720ee48b740b5800a01ec24f8199134613a41f383e5001a0e5a059c46325b9029e0328b9315d60e0461440a380f6311456d8a07182a31240478b948143241c2c683c114420efc38782170ba2169c7c94097909e02cc768408d988a30545fb8fd515b5022e4ca85a30ac61aec9b5855f06cd01c631780650026075a035c29d08a244d40da837b0dfa1e12020c4f9000a3b2a01fcac700ca3d7201ed1cb10061d1c3ba80a709ed00be54d801a804b2344035922d01164ddc564401b84fa01c40174007800e1dfc0ab84b3007a0f2c020900902a604a425784ab0f4e006c80280971e2e12fc2868025008a034a012c3db0fc600944dd8147050e318c7e840259f06109c7c3401b825200943298e111e2e02dc26e850b0a1a008c0d7827b01ba105c2a9801a804b025c8338025043a3e12012cc6320b5001e3bf8157007a0f2c02084af200a1dac3d3803d0efe0f2c0ab84ab095e054c0038129008212cc80480a1007e00940a0403f8efe055c255803d02a604a425983cb0082402470887a70ca61dac25780071e2e142c05084dd007e0232050c59104b63c5c28584bf1c22194c1ed8117003613740c4912701462044053926102b202840ca8a2f14f610944f840a18ca61644053825b102226e428e804308f60e2c82f8e69109e3f4c6cc404180820c0c0208655007a1dfc0a9812902ae12ac05a8e111e2e1374285812f014200fe0ac803f0b1209ba050c76b0f4e1dfc0ab84af007a054c003812900820284046412f8ed61e9c3bf8157095e00f40a980070252010405083db025d0236560808c816b02843bf8157095e1e9c05a8f7a825f04bc0a0c883011b26ec046412f822a056205ac9bb1cc20a4c80a40a18efe055c255803d02a604a402080a11e2e0c0c0a4850d004606bc100867305fe141447c8aaa814301043bf8157095e1e9c05083031ef5028605080972106318c86240a19b6a0b0404b82ff20d6318c84b40418efe055c25784b30f4e05241ed812f0362416405a85ef1b6a44b4160821104963d14020849b014102d605a8141096612ac867850d20b2034c02090e2816b12ac86784b320b236d42198ea50a1a02d20d8c77f02ae04bc2598f810f4e1dfc0ab84b3137607ac733412f8efe055c0a483db156606c43bf815709561dac25284db037e12ac259917307a204bc74290b521921e2484541bf8956433c259814907b60c9415841b18efe055c0d884ab219e011424d8023035e143411441b182920f6c559408d807a023472284bf08c1067e50d88991425064e23c88ee8323030c0f240bb81763b520bcc4db04263e3a0acc4c50b120d840ac417785ea059a0afc7492745057622e8f5d0442277a0acc6bb092105366248347182505162ff8860827f01ec195413da5f64cda09dc55d183d04be21384b3208900ae23f802a824720943b984d7041a080c084411b83ce0e1496f410f83de4cb206bcef9022903064e88018815b3294776402780ca036402580651ea23be408d80650096035c056801304ea21640878123048e087c060855f157a009a060c04b00ca004c13a80d7015a03048b98b8f1bd647ec9bf8b2b05f210ec0fe8312824745cc31b410f9fae043a08dc12d1615) (ReplayFast.packedGroup 6 0x2ac9d780a7068a024a033c08f178a0cac0c680a300f6019c064808d0072024406580ab275e037456c89d5157e0bb4057830f04da0e5455d85f315b903760658029268a2fcc4c092e681971a64564408f8656023401c808f0122032c60a8c1315920df40148c1681970d3c07380ab25ce03c2048cbaf17720d14583408f80f600e40488bb7175e27d40478bb4812301ec01c80911826281405593af13c1024603d809113f211bc79f409181563cfc04840c9811a2f1438b86c10e32037445f87c70196475c17686d301920cc419788c7044e09b407585f301ca305454280ab047a0e0c0a240eb80724eea072c72d0be6039405583830c5208140a240e58bfe0eac606868b01d604cc604845d08b1032e45f83ab0f8e1b0401c8bc50196039c072814d068e17fc39a8be5053a0df446386d1181e4a1c3ea87d10f720404166868b04da127c60640dd8e2e023401c8bc500f60634941895b04da03bc5ad8b9313d22df42ff80ab02b601f406e40ef811a1c5c5e2895b0ec2063403d8067251e03bc17f8bbc81df00e404686c10e2e2f144ad80e500f60634033876101de1aa42e987b281cb30546248bb90f6e2fda065ca6f15061edc53340678656028c5e280cf00ce032c073895b05da02bc38b821d16660db2033cbc50072028c17d86c9224e0cb438f8485043a0e9c45e806681972f1401c801301960234051902501ca08749e88e590532024a072c31b231a3ef4181902901ca15dc35481031cb1032e9b580cb0b1a2442072c31b1a0a08741e980e481cf2abc014898081cb01a47829025203e3ef480e8f29141e121a06ecb7d27a2308c4cc40a3978a028c1809127065605cc27840a7940e2ee44f08ada81470cac046803900f605ac2e98093158243840344093967e277459486311e662c1c39c80ab1ac102361958bc5011a06349e880390ba6024c5158f5d045d024e05380f106562f140c6808d27a201ec01c85d3019e028c92088cd01263b14063c65d068a18c2049c039012607cc1c080ab25cd029e195807b0072019a046c32b00f600e403380fd178a037410e86910072174c07391d7014e02340f98d8d019d0236055832b04f6070c04640a781e22f1419580dd00f628b407391d701fa0a6c13c80c70072029c07b84eb09b603e405580e525ce0d1408240f98ba607cc60a89f91826302c163839c81ef2f148eb832b00f60f7414d81cf04f503c65808b3a81cf185c07e832b00f600e45e283d51179037601c832b00f62f14941871f05be03e41a9867301fa064c16d40d3872623fa01dd13f155d00e65e280d308ba037401d91d7007203941a28105119d039658880ce807300e406e408d81ce03941bb808d068a233a01dc06501ba0244069845d065603dc03e84f102e603c41a288cf167600ec0628a99048e043c082c02914e503c662284f1178a0cac07b83d5031a0f24032829b00fa129c06e80910482034c22e92ad1c3e20dc61987710216041c41680df1772031422d80f115b503de06e832b178a06349e8803981ca129c032809101a6117401c80ce81cf2c741a28bf681cb2a641a28ada81bb2ca41958bc501ca037424283d5022a3f5c847888281bb01944fc8c110486034c22e84a7182a03942a288370ee220cc4049167106a20846068bc506562ca406e860b01ce2b244e0807d053613c408580df01c6116c5d780f18a36508a073c68b0486031445a81090532037c105820d03c6116c0ef84d7080e04c42588259086d03960698bc5065611742538c1101ba01944fc824323ae2f942a288370ee2039c275831701e2039456440f18c3e091c4e0814300fa492419140e7a3ae2f9460884a7088200140728ac91382041400e40e588a22df206ecc0900ca27e40728243031a151470f883700fa1dc49e881090cba2df2069c065003202ac46b40cf9dfa2bd2055c32b00f60244055846d188902ae1a2803e814f13ac472409193ba0d145034087846a0904564401ba64e006a02bc00700310106090800780ae001c03d849c800f015c069800700ae0e6c09f80650ba611742e0400780ae17dc04880d300f613ec27c8087084a001c24d804100f63a347c982e70039001e0798057000e04648b882332666012c92085570c4a0e5c24f83b281230c6402b80d300f64f6a043c4c70625015e02b80651886015c003849b00f6021c12883c702e24d0c1c6817b1722311c2f9901901562c8453483491801021e4c5807b15be11740328127014e304202bc0e700ae021c048934302e2001c1b9838d019d0246043817104a20f1c03d8065167a22549a185ab00d213e45a682ba810f117402b800701ce021c048889f00ca304a043cac908ba021a02bc00708ba01ec06e80f100ae03dc51289c515a1015e0328057185103de00380dd00f62b7c07380650db611742a2883d0fd634bc60b40f180ca2cf42ad848316690376073800708ba01940b880dd167a2a94584823906662a7a06ec17104a20f1c003845d00f6019406e8aeb144a2adc576823f022103760b8807b00ca03740788a8e81bb05c412883c701ee05c412883c7000e11740328c5d01ba192c0668be281ef117411c80650e7615143c585ff17820d24328856e81cf001c22e806517262aac11c80e7160a03dc5c58251078e05c45d48b61022316fc31940f780f6293c22e89c481cf039c00385b91556)) (q (ReplayFast.packedGroup 6 0x3ae203fc057116a27e2038c05700b22b244fc8b2914de021445a805914de2b2460880190ee220dc6848f11182e017460a405980b201c401a806700ae020a038c3b500e21a9401c873900fe016402b808d251e280c17182411aee1fa43f087730f9e2b5c04a8087185d0256120860b018a0fcc105811b188e1d0c152818917e61b041bb8358811b016402b809f01072cec0418a0280e3016402b8a0300b201c401a80671676020e04a8a8080e3016402b8083013e01c459f8095150901c603f8059076a1d1c03886bf16762a0456b83430d020c2c61a81e1009d01c600c8057013e0ed400985c90b8e18bc0388827045a1b54104808d119e02561a19202811b2874062872e810701d4622407f80b2015c34b8a03188a1ce40468067076a1a5c01c86a10d12016412080951aee10e43f287e91676264c4cb8c3d09e22b5c410886f0ee6031445a83f3010601fc10680e102e63c9c357812309b204c43a88848812b109400c408d8d2e249a02cd37700b20ed400c803900bb01c404c405980ba0164033c18d006a4f4202cc3b500ce017402b873f00b21d1c34b937702561afc34092e709e60de48eb8a6706862c7202ec0570e7e01642f483b50172023402e89c5143902361da806780724dda02ec3b523d20bb404640599412019402e8059003101765a08241076a117402e8a87051e021427f83bd041a1e0a02ec45d00ba2d041da8067066e028c5ed940f1382311c046c20925cd019e22e9377188d01761da803900ca311c9bb8059941211b4623404b80ba00b4033808d00b2012c6218a8300ce025456c8c370e624bdc90a837f03060a8204ad24d0059019e94f80599886017402c8ad900ce304c8f38b9280cf310c02e802d00ce0236625839b120d019e01687491506012c61b805915b2054411f86931066459c0d18bf5071a45fc5028b93070e064202cc02d249a2a0c6098343167900b604a805915b200b40468c12805b019c02c8ad91892012c61b8c43005a2a0c0a8834117ae03345fa81b523aa0dec5c9402d809630dc624805915b2310c1e18c4b0cd614b40168bf480cf012c0338c4b078613ea033cc49009630dc335805915b2310c11c840f0a5a3d0c34484fb17ea256c5eb405998920254033805914424a7a02cc04b186e310c03d8a0506e61c0c02c4067816a312c8c38c130156149c1b98066816b012c61b8c49012a310c03d8a0500ce0dcc44d91c50d8e304c1c78bf480cf02545108066812b012c27d405d80f601aa02cc0291895012e02e8c4b0096304c02c83831725012e0358057000e012c62084c7012a06cc0db81bb15b22fd41c7871321d606b41b787110b5d0256035805d012a126c003812126860dcc0fe80dc812b032c035c47f0181017602e8063800e11fa02ec51f15b2310c26280c1093601746099165176e4b4c5c9839100d62fd202ec07b076a47142f6837306ee3e445fa85f707c5012e0258c4308da03fc031404b940a0174609804b0a32312a02ec2510936001c02e8b928097281403d8a830a36012a02cd1c51885012e11e87330dc20ed44a783bb0fd220e456c88b11885010e003801a8003000424d8007024200a4025804324b616bc06740018936001c0008120808301ec431805700ca28341ec841b067a184a000c0df00020c2418382fb22e6010424d800726ce01ec7eb8095016a016402b807b00ca4eec3e386210be63cd482b9031114a2ec204ac49b000e4d9c03d8065167a02549f387c7167e05942f988a4812b015c003807b00ca0aec54d8a0c8083126c003936700f6019407f8069065a11cc7eb83b9146e295c2f980948003000477c804080030bec1848373060e3c9c80c8a0b0936406c7fe8e570002403206fc49b000e0944076804081bb310c56c873d1895034e5b6846516d1033e0d680568197001c24d916a815f126c00381248083126c02040a780ca1bfc80c409795722b1450c409196762a041a48c44806b00d40488f05012d024605191ab007100d605380a3235600d404880cb15fd024605191ab015e029c01a89db02d62e8c5c2873900ca27bc22e807d031e024431181a901be038c1aa86c516be3b3c29c8b02806b276c03280a70146033c4f9861b235600d422e819d26ee0d1437440cf88ba028c8d580390146276c0538243015e46ac03e81c526ee05b439b91fd07a6034c70f883716fe1dc4581810b01c62d6204bc065012e376c76840cb97460d145c240af93b600a4036816b048e04dc996821d019601d40578373063223e44b48a6503aa34a44b181f0815f091c0b58137265a029c0578065003218dc45092f90b3502be06580a72356117403a80ae81970874053813700da46ac0328013081218dc303845d01960dcc05740cb848e05ac996830f12d20ec2059c8f5043a029c4ed8637148a01a4910845d25060b148b740af8072263a053c0b3015e029a064d221007102ce47a80a700a202be0ba8038814f01941aa89db035e029c03b860b13b6019400983dd035202cc05788a28167116c074897b10be002a053c0a7015f011441840a780ca39da051c05111e9024e00c91c1035902465c289ef0a0e2e62047c19f08160992046c07b1886274497383811725021e06280b280cf033c195807b011a00e403381d1011e30545d78c1313f21cd42ff80e3010e15aa047c06703a20cac03d808d0072) (q (ReplayFast.packedGroup 6 0x3e004860b002a3f5c00581150c6e003c0154015801618dc004800b000600a400b80bd0c7a014c5e788ab000a169c08a8055015200bc17b91268017000c0058ffb00123f5c00a8115009a23d4007c5a922ea16340078044802b002c00a8003007225ea00bc0031ff500563a5800b00063fec9108fd7004604548b1804d0432444400385c28017002c00188311fae3b82005c0170c7a2f3c00586dd039a111473f93651562009c00482250512005428d8056802f2f3c5588e7f179e002c36e80170072009e0ee88f4802f000c75c401393222d9413e4009800600d400480471dc2008c91080a30071002604d806d00464884004863700d211744b0874301710026028936b2202008c00b803100ee000c0d781ca800704dc00480030e8e18e400480130b921c64306803d24320452009c8f500130024019803f1cae48840d2861b004e01042758f6f074e2ccc009860d196a44640b4802d201e00341f8901701164b5405f86d6802700dc009403f819200ca016c043005900ce01f8ef9022a00cc2d48009095640348e5936b24c616347b79085081a010433b403389f218dc22e8ef9022a002425584d500660094852403f825a2b0a019c63708ba009404b8e57201a406480b900f0afe23f4019400989f6002406d8b33006e3be408a803f0012036c77c8115166600dc31b845d2666009413e403780ce091c13b80d68013183465a922103ea0604921803700b6009c18c8f5f001204ec157405b8c1a32d49cd40598b76388201dd0191d7210ac80840078002001c3a58960800f0004003803b0046012ea0c8114807748840004007800201dc305874b0f2248840258327041e001c01d84f88097449ca1c84f8807700ec24f80010e961bbc03b8177012500ee22e802500c5001e0c4803b000e1b640254057848e2f9a027c295009d00ae015810c809f15dc1d1404382d6010a025c729214a044c02d403fa66649e2014c7bd0052172435e85c5022a18e438c860d007900a63de842f008213ec2e287bd034e06ac08a802901f6059c0bb807901ea00fa014c0db0b8a1ef408a85a902c205bc3c980bb05110006000806a802b00040144007800e0052024c00100910116003824e8087001c3904041800212a201fc007135900ee003883a8063001c3b6402d80020352010c00113d1006e305869c8027000406c400780260006010800700360194000858d01423f6c566803a8043126c00d806500ae01ec07f80210b1604e47b085cf0e2a052a010c00700ae126c0188967085a00fa003c01b00ca174c38380070dc2029a003c007003601942e986b5016e013a003c01b00ca174c1e28007009e008400d80650ba60f1402b8065005a0e0c9d64021800e006c03285d3078a41bc02587ed0be6013a003c01b00ca174c1e2849b0d7a1ad42b4808b00ae001c37081c711d21b4436980410272169c566858d00860084557824911a6047c11182ab0b5d00860109068808712d40bc40418036022c03281c70102015a01fd00d1ee60a4c72d401b803600c601f80568037006c07980ce8037006c12480ae805b00c402b401b80ae001c032802d00d201045c98043214a006c0b1833d01a5010e022806500822e4c016805709361c1c04c8059008611ac4c5405980021a9a022c041005a126c03d87c7067e4cc40668045000208c40214045893628aa020c02d0936010402180011455010e81282991cb10106034802d06e601641e280410936001c04c85cd26ce50ea020c07b10c642940218045008101661b9802d00ba4d0c02c405d86e64b4c09f405980f601943e3820703d24eec047853b09262292016c02d00ae0164353800111da0f14468906c80b30194025402d80ae40645188065005900ee02b800700f6019401d93f514f501161a1833700ae01ec52d841a8077015c03280ff02960d0c9d64009834a0022015cd050166341410e8069008a126c0ae8d05005500a606380a4802b20ec2f28014804b00a40128075019100a602c805700762ca44fc8c1100e200a45be403b8e96489c02b803b00ba27a45558b91257203345ba405d8076015c02e8ad713aa206c03e405d8076015c02e8a0301a203344fb405d8076017402b809f004a0064061809d1502024404280031c49017602b89dd15322cec04e8af48077020c01d8791150d00ee0128349003200ec5cb805d172900ee02b8019004a0d2404f8791189a2b74504800301862302012c02500b2015c01d8b2913f230445be8061005329bc0428029182e01f639890f680c3019c012403ba356009601292210076009400c805700fa27a40308aaa80fb000c80c82152629018601d80190006015c0308a4b0eb1018602b8060807700ec02b802524422a0459d8a03010a018604f8e568077009401d8adb2442015c4ea82431036287478888370ee204f201dc07d004a00ec02b807f139e281c06684f913ee135427d80d106f612ac50480610a32280201dc07d00fe02740618057013e08e4012803b010e2a1439b91fd106e1dc495b88bb14a6082c2b6810d01b21e6492b4087810a020e3c88b408077030c11c803b020d01fe02b89e914862e543ac8737016101f6910802580b2015c6088187004a00ee3b888370a7d009602c8ac900ae01fc03e8c1113f2006406288bb0416020c253914724ae05240388b3300ae00ec01240838006) (ReplayFast.packedGroup 4 0x1000e0014001803a800b001c001801d1fae50640078007000a1bac882800904c642cc8648faf1eb6017c0d08a10801344140028fd7001e0024005800700060a6400681bd03421094305845b074e28ba006c00f05321bac7eb83650012000c88290d1000a002ca0c80070c36219c3cf8753002244dc85a84251eaa1aa4027910f001a2cfc2cf82831fb10046a0c80050dd600247eb8003220a4344007829906ca004c003861b058610ac29490b11e921aa40448f5509862b4c59f90af0022155c3a393a3235d004e00580070006004c2cf859d1d5602b459f84250e8e443c00f401390ce1e7c3a98c72801f001c0018009029e50645228003000e00240a79419001e08dc7eb800300b2391a007c007000600240a794191cf21bac2a08b3f0d5238cc0aa90588017001c00580fb00ed002e00c8007001204540028048800f0024003804b00ee002c0098441001e0062009c0070b5209b403b80090c16002c0b3845d283200944019347002617240b680730269004e02286b0800f004c7eb8007220a1bac18c401380ee182c31a86370e961d1c001845d004a2f1477040078012005408a80170e9615b40038012802f002c0078373133100567eb800915820dcc03b801b248d003e010846d1721002e007800b00dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30504 : (runProg 6 (evenMask 217) (s30504,get4 s30504 0) p30504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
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
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h92 h100 h102 h108 h110 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R Z7493 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z726 15),(R (R Z4863 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R Z5703 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2821 63),Z6626,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z149,Z3876,(R (R Z7671 u92 92) u118 118),Z149⟩,⟨(R Z966 u84 84),(R (R (R Z5017 u36 36) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u90 Z3007 90),(R Z6881 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z366,(R (R Z4190 u84 84) u86 86),Z366,Z366⟩,⟨(R u90 Z1322 90),(R (R Z5205 u84 84) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2313,Z6174,Z2313,Z2313⟩,⟨(R u63 Z3235 63),Z7024,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4512,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1514,(R Z5366 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2548 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R (R Z7214 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R (R Z7515 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4918,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1925 38),Z5745,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2871,Z6714,Z2871,Z2871⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3998,(R Z7746 u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z1032,(R Z5070 u84 84),Z1032,Z1032⟩,⟨Z2130,Z6030,Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z6914,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4262 u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,(R (R Z5254 u84 84) u112 112),Z1364,Z1364⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6222,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u127 Z3258 127),Z7062,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,(R (R Z4588 u36 36) u100 100),Z579,Z579⟩,⟨(R Z1550 u86 86),(R (R Z5412 u86 86) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2610 49),(R Z6444 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7264,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R (R Z7543 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4941 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R (R Z5780 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4044,(R Z7815 u118 118),(R u38 Z256 38)⟩,⟨Z1094,(R Z5134 u112 112),Z1094,Z1094⟩,⟨(R u110 Z2169 110),Z6078,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3124,(R (R Z6952 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R Z4306 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1404,Z1404⟩,⟨(R (R Z2477 u44 44) u46 46),Z6268,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3291 127),(R Z7117 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4696 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5508,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2669,(R Z6492 u92 92),Z2669,Z2669⟩,⟨Z3559,(R (R Z7312 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3832,Z7605,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4989,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2033 38),(R Z5947 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2961,(R (R Z6800 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z302 15),(R Z4126 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨(R u108 Z2223 108),(R Z6124 u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3177,Z6993,Z3177,Z3177⟩⟩,⟨⟨(R u90 Z488 90),Z4440,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1481,(R Z5326 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3341,Z7173,Z3341,Z3341⟩⟩,⟨⟨(R Z694 u46 46),(R Z4777 u84 84),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1736 u36 36),(R Z5647 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2738 113),Z6566,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R (R Z7398 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R (R Z7500 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z4867 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1873 38),(R (R Z5709 u36 36) u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2837 127),Z6643,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z163 u36 36),Z3882,(R Z7686 u92 92),(R Z163 u36 36)⟩,⟨Z973,(R Z5051 u112 112),Z973,Z973⟩,⟨Z2089,Z5999,Z2089,Z2089⟩,⟨Z3018,(R (R Z6887 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),(R Z4206 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1332 90),(R Z5221 u84 84),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 Z2326 110),Z6192,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3244 63),(R Z7036 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4560 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1522 u26 26),(R Z5371 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2569 113),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,(R Z7227 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R (R Z7521 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R Z4924 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1931 38),Z5751,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2883 u24 24),Z6721,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z212 1),Z4006,(R Z7766 u118 118),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R Z5077 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,Z6040,Z2135,Z2135⟩,⟨Z3086,(R (R Z6918 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z406,(R Z4270 u86 86),Z406,Z406⟩,⟨Z1383,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1383,Z1383⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6230,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u127 Z3263 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4634 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6455 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,Z7271,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R (R Z7549 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),(R (R Z4948 u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2010,(R (R Z5786 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u49 Z2929 49),Z6763,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4054 u84 84),(R Z7852 u118 118),(R u38 Z265 38)⟩,⟨Z1129,(R (R Z5138 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u108 Z2176 108),(R Z6096 u118 118),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3137 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,Z4320,Z459,Z459⟩,⟨Z1414,(R Z5296 u84 84),Z1414,Z1414⟩,⟨(R u49 Z2511 49),(R Z6288 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),Z7137,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4712 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z5601,Z1659,Z1659⟩,⟨Z2684,Z6535,Z2684,Z2684⟩,⟨Z3575,(R (R (R Z7318 u24 24) u88 88) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7633 u92 92),(R u65 Z115 65)⟩,⟨(R Z889 u26 26),(R Z4998 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2040,Z5960,Z2040,Z2040⟩,⟨Z2976,Z6811,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1259 u26 26),Z5190,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2271 108),Z6136,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3199,(R Z6999 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z496,Z4460,Z496,Z496⟩,⟨Z1494,(R Z5344 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩,⟨⟨Z702,(R (R (R Z4789 u36 36) u86 86) u100 100),Z702,Z702⟩,⟨(R (R Z1761 u100 100) u102 102),Z5660,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2745 113),Z6579,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z7402 u24 24) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u15 Z739 15),(R Z4899 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1897,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6666 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3922,Z7696,(R Z167 u36 36)⟩,⟨Z980,Z5056,Z980,Z980⟩,⟨Z2107,Z6008,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6898,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z383,(R Z4224 u84 84),Z383,Z383⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5240 u84 84),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u110 Z2330 110),Z6198,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3250 127),Z7045,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4572 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),Z1530,Z1530⟩,⟨(R u113 Z2576 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,Z7248,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7528 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z758,(R Z4929 u84 84),Z758,Z758⟩,⟨(R u38 Z1940 38),(R (R Z5765 u36 36) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2902,(R Z6729 u118 118),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z226 65),Z4020,Z7775,(R u65 Z226 65)⟩,⟨Z1075,(R Z5086 u86 86),Z1075,Z1075⟩,⟨Z2146,(R (R Z6048 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3099,(R Z6934 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z415 1),(R Z4288 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),(R Z5265 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4644,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6462 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3527,Z7291,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z792 79),Z4955,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,Z5820,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,Z4074,Z284,Z284⟩,⟨(R Z1154 u24 24),Z5147,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2181 110),Z6108,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3153 127),(R Z6975 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,Z4340,Z472,Z472⟩,⟨Z1452,(R (R Z5309 u84 84) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7150 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4751 u84 84),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5607,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6543,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3591,Z7329,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7642 u92 92),(R u65 Z126 65)⟩,⟨Z925,Z5004,Z925,Z925⟩,⟨Z2050,Z5968,Z2050,Z2050⟩,⟨(R Z2988 u26 26),Z6840,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4152 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R (R Z5196 u84 84) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6147,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u110 Z3209 110),Z7008,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1499,(R Z5351 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7204 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u110 Z707 110),(R Z4796 u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1787 u36 36),(R (R Z5667 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6596 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3633,(R (R (R Z7409 u24 24) u88 88) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R (R (R (R Z7510 u24 24) u88 88) u92 92) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4909,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R Z5734 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6703 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z189 u100 100),(R Z3982 u84 84),Z7722,(R Z189 u100 100)⟩,⟨Z990,(R (R (R Z5063 u36 36) u84 84) u100 100),Z990,Z990⟩,⟨Z2113,Z6025,Z2113,Z2113⟩,⟨(R u127 Z3056 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z394,(R Z4243 u84 84),Z394,Z394⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5246 u84 84),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u110 Z2380 110),Z6207,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3254 127),(R Z7051 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1538 90),(R (R Z5393 u86 86) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2595 49),Z6416,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7255 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R (R (R Z7537 u24 24) u88 88) u118 118),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4935 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R (R Z5772 u36 36) u100 100),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6736 u92 92),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4034 u112 112),Z7800,(R u65 Z237 65)⟩,⟨Z1084,Z5124,Z1084,Z1084⟩,⟨(R u108 Z2165 108),Z6058,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3109 108),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4676,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1629,(R (R Z5471 u36 36) u100 100),Z1629,Z1629⟩,⟨Z2652,(R Z6470 u92 92),Z2652,Z2652⟩,⟨Z3540,(R (R Z7307 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4981 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R Z5870 u112 112),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4108 u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5154 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6116 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),Z6982,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4360,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1470,(R Z5316 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6346,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7160,Z3325,Z3325⟩⟩,⟨⟨Z683,(R (R Z4768 u84 84) u86 86),Z683,Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5615 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6559,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R Z7368 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7650 u92 92) u118 118),(R u65 Z130 65)⟩,⟨Z960,Z5011,Z960,Z960⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5982 u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),Z6860,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z5201 u84 84) u86 86),Z1287,Z1287⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6163 u118 118),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u110 Z3222 110),Z7015,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4500 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1504,(R Z5361 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,(R (R Z7208 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4849 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1808,(R (R Z5671 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2775,Z6607,Z2775,Z2775⟩,⟨Z3642,Z7478,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R Z7494 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z5705,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z153,Z3879,(R (R Z7676 u92 92) u118 118),Z153⟩,⟨(R Z967 u84 84),(R (R Z5018 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,Z5995,Z2084,Z2084⟩,⟨(R u90 Z3009 90),Z6882,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4192 u84 84) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1323 90),(R (R Z5206 u84 84) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2315,(R (R Z6178 u24 24) u88 88),Z2315,Z2315⟩,⟨(R u63 Z3237 63),Z7026,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4516 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1515,(R Z5368 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2549 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7219,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R (R Z7516 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),Z4919,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1927 38),(R Z5747 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2880,Z6716,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z200 1),Z4000,Z7747,(R u1 Z200 1)⟩,⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨Z2131,Z6032,Z2131,Z2131⟩,⟨Z3068,(R Z6915 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z403 u88 88),(R Z4264 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1366,(R Z5255 u84 84),Z1366,Z1366⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R Z6226 u118 118),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u127 Z3259 127),Z7067,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4624,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1553,(R (R Z5413 u86 86) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2621 113),Z6448,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,Z7265,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2006,Z2006⟩,⟨(R u49 Z2921 49),Z6756,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,Z4046,(R Z7817 u118 118),Z261⟩,⟨Z1095,Z5135,Z1095,Z1095⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6080,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3125 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,(R Z5285 u84 84),Z1411,Z1411⟩,⟨(R Z2478 u46 46),Z6272,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3292 127),(R Z7126 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u92 92),Z5591,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2670 u36 36),Z6495,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R (R Z7313 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3842,(R Z7610 u118 118),(R u1 Z101 1)⟩,⟨Z864,Z4990,Z864,Z864⟩,⟨(R u38 Z2034 38),Z5951,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2965,(R (R Z6803 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R Z4128 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5185,Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6131,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3182,Z6994,Z3182,Z3182⟩⟩,⟨⟨Z489,Z4448,Z489,Z489⟩,⟨Z1482,(R Z5340 u86 86),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R (R Z7174 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4780 u84 84) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1758,Z5651,Z1758,Z1758⟩,⟨(R u113 Z2739 113),Z6568,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4876,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1874 38),(R (R Z5710 u36 36) u100 100),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2840 127),(R Z6647 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z164 u36 36),Z3885,(R (R Z7687 u92 92) u118 118),(R Z164 u36 36)⟩,⟨Z974,(R Z5052 u112 112),Z974,Z974⟩,⟨Z2090,Z6003,Z2090,Z2090⟩,⟨(R u63 Z3024 63),Z6890,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4210 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1333 90),(R Z5236 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2327 110),Z6194,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3247 63),(R (R Z7039 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4561 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1526 u26 26),(R Z5372 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2570 113),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7230 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R (R Z7523 u24 24) u88 88),Z35⟩,⟨(R u79 Z753 79),(R Z4925 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z5752,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2884 u24 24),Z6722,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4010 u36 36) u100 100),Z7767,(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5078 u36 36) u86 86) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨(R Z3092 u44 44),Z6923,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1387,(R Z5260 u84 84),Z1387,Z1387⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),Z6232,(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨Z3264,(R (R Z7085 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u108 Z604 108),(R Z4636 u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5436,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6456 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z7277,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u65 Z67 65)⟩,⟨(R u79 Z787 79),(R Z4949 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,(R (R Z5787 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4058 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1148,(R Z5144 u112 112),Z1148,Z1148⟩,⟨(R u108 Z2177 108),Z6098,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3140 63),Z6970,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z460,Z4324,Z460,Z460⟩,⟨(R Z1415 u26 26),(R Z5297 u84 84),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2514 49),Z6292,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7143 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4716 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5604 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),Z6536,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3579,(R (R Z7319 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7637 u92 92),(R u65 Z116 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4999,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z2044 38),Z5962,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2977,(R Z6819 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),Z5191,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2272 108),Z6139,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3200 u46 46),Z7000,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u90 Z497 90),Z4464,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1495,(R Z5345 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,Z7199,Z3359,Z3359⟩⟩,⟨⟨(R u110 Z704 110),(R Z4791 u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1762 u100 100),Z5661,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u38 Z2756 38),Z6580,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3619,(R (R Z7403 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R Z4904 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R (R Z5714 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6667 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z172,Z3976,Z7705,Z172⟩,⟨Z984,(R (R Z5057 u84 84) u86 86),Z984,Z984⟩,⟨Z2108,Z6019,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z6899 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z386,(R Z4234 u84 84),Z386,Z386⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5243 u84 84) u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u110 Z2331 110),Z6200,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3251 127),Z7046,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4573 u36 36) u100 100) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2577 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3462,Z7249,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4930 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1943 38),(R (R Z5766 u36 36) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2906 u118 118),Z6730,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R Z7794 u118 118),(R u65 Z227 65)⟩,⟨Z1081,(R (R Z5092 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R u108 Z3100 108),Z6937,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4290 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),(R Z5266 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6248 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5466 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6463 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R Z7292 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R (R Z7556 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4956 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2024,(R Z5843 u112 112),Z2024,Z2024⟩,⟨(R u113 Z2946 113),(R Z6791 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4080,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1168,(R (R Z5149 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2182,Z6111,Z2182,Z2182⟩,⟨(R u127 Z3154 127),(R Z6979 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4344,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1456,(R Z5310 u84 84),Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z6311,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7151,Z3320,Z3320⟩⟩,⟨⟨Z676,Z4757,Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5610 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6544,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3593,(R Z7336 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R Z7644 u92 92),(R u65 Z127 65)⟩,⟨Z926,(R Z5008 u112 112),Z926,Z926⟩,⟨Z2066,Z5970,Z2066,Z2066⟩,⟨(R Z2989 u26 26),(R Z6846 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R (R Z5197 u84 84) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6148,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u110 Z3213 110),Z7009,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4476 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1500,(R Z5352 u86 86),Z1500,Z1500⟩,⟨Z2541,(R (R Z6372 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3397,(R (R Z7205 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u110 Z710 110),(R Z4797 u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1788 u36 36),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,Z6598,Z2768,Z2768⟩,⟨Z3637,(R (R Z7410 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z4910,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z5736,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z6710 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z3984 u84 84),Z7733,(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R Z5065 u84 84),Z1023,Z1023⟩,⟨Z2115,Z6026,Z2115,Z2115⟩,⟨(R u127 Z3057 127),Z6907,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z397,(R Z4244 u84 84),Z397,Z397⟩,⟨Z1341,(R Z5247 u84 84),Z1341,Z1341⟩,⟨(R u110 Z2381 110),Z6210,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3255 127),Z7052,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,(R (R Z4578 u36 36) u100 100),Z562,Z562⟩,⟨(R u90 Z1539 90),(R Z5394 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2596 49),Z6423,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,Z7256,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R (R Z7538 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R Z4936 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1978,(R (R Z5773 u36 36) u100 100),Z1978,Z1978⟩,⟨(R Z2910 u88 88),(R Z6746 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4036 u112 112),(R Z7801 u118 118),(R u65 Z238 65)⟩,⟨Z1085,Z5126,Z1085,Z1085⟩,⟨(R u108 Z2166 108),Z6062,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3111 108),(R (R Z6948 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4298 u86 86) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6263,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7108 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4680 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z5493,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,(R Z6472 u92 92),Z2656,Z2656⟩,⟨Z3542,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7572 u92 92),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4983,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2029,(R Z5871 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4116,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5155 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),Z6119,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3165 127),Z6984,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4422,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1471,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2529 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R Z7170 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z688,(R Z4771 u84 84),Z688,Z688⟩,⟨Z1712,(R (R Z5616 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z6562 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3602,Z7380,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R Z7651 u92 92),Z139⟩,⟨Z961,(R (R Z5013 u36 36) u100 100),Z961,Z961⟩,⟨(R (R Z2080 u102 102) u112 112),Z5988,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u90 Z2998 90),(R Z6861 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4176 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1319 90),(R (R Z5202 u84 84) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6164 u118 118),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R Z3225 u118 118),Z7019,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z507,Z4502,Z507,Z507⟩,⟨Z1508,(R Z5362 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R (R Z6376 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7209 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u110 Z716 110),(R Z4855 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1809,Z5697,Z1809,Z1809⟩,⟨Z2806,Z6619,Z2806,Z2806⟩,⟨Z3644,(R Z7486 u118 118),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R (R Z7495 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z728 15),(R (R Z4865 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5706,Z1817,Z1817⟩,⟨Z2829,Z6631,Z2829,Z2829⟩⟩,⟨⟨Z158,Z3880,(R Z7677 u92 92),Z158⟩,⟨Z969,(R (R Z5019 u36 36) u100 100),Z969,Z969⟩,⟨Z2086,Z5996,Z2086,Z2086⟩,⟨(R u90 Z3010 90),(R Z6883 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z375,(R Z4202 u84 84),Z375,Z375⟩,⟨(R u90 Z1324 90),(R (R Z5207 u84 84) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2318 u46 46),(R (R Z6180 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3238 63),(R Z7034 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4538 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1516,(R (R Z5369 u86 86) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R (R Z7519 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),Z4920,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1928 38),(R Z5748 u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2881 u24 24),(R (R Z6717 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z201 1),Z4002,(R Z7752 u118 118),(R u1 Z201 1)⟩,⟨Z1048,(R Z5072 u84 84),Z1048,Z1048⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨(R Z404 u88 88),(R Z4266 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1381,(R Z5256 u84 84),Z1381,Z1381⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6227 u118 118),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u127 Z3260 127),(R (R Z7068 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4628,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5414 u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6450 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z7269,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R (R Z7545 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u15 Z768 15),(R Z4944 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2007,Z2007⟩,⟨(R u49 Z2926 49),Z6758,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4048,(R Z7840 u118 118),(R u38 Z262 38)⟩,⟨Z1096,Z5136,Z1096,Z1096⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z6094 u118 118),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u63 Z3127 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,(R (R Z5288 u84 84) u112 112),Z1412,Z1412⟩,⟨(R Z2479 u44 44),Z6283,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3294 127),Z7127,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1656 u88 88),(R (R Z5598 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),Z6503,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R (R Z7314 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,Z7615,(R u1 Z103 1)⟩,⟨Z887,Z4991,Z887,Z887⟩,⟨Z2038,Z5956,Z2038,Z2038⟩,⟨Z2966,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1256 u26 26),(R Z5187 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2229,Z6132,Z2229,Z2229⟩,⟨Z3188,Z6995,Z3188,Z3188⟩⟩,⟨⟨(R u90 Z491 90),Z4452,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,(R Z5341 u86 86),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R (R Z7188 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z696 u46 46),(R Z4781 u84 84),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5653 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R (R Z7400 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4885 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1879 38),(R (R Z5711 u36 36) u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2841 127),Z6652,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z165 u36 36),Z3886,Z7689,(R Z165 u36 36)⟩,⟨Z978,(R Z5053 u112 112),Z978,Z978⟩,⟨Z2104,Z6006,Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6892,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1334 90),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2328 110),Z6195,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3248 127),Z7043,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4564 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1527 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2571 113),(R (R (R Z6396 u24 24) u88 88) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3456,(R Z7235 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7524 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),(R Z4926 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1936 38),(R (R Z5761 u36 36) u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2885 u24 24),Z6723,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4012 u36 36) u100 100),(R Z7768 u118 118),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R Z5081 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2144,(R (R Z6046 u24 24) u88 88),Z2144,Z2144⟩,⟨(R Z3094 u44 44),(R (R Z6932 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1388 u92 92),(R Z5261 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,(R (R Z6238 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4638,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5447,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6458 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,Z7282,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R (R Z7551 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),(R Z4950 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2016,(R (R Z5788 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6777 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z268,(R Z4060 u86 86),Z268,Z268⟩,⟨(R Z1151 u24 24),Z5145,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2178 108),Z6100,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3151 127),(R Z6972 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z463,(R (R Z4330 u36 36) u100 100),Z463,Z463⟩,⟨(R Z1418 u26 26),(R (R Z5307 u84 84) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7144,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),Z4724,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5605,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z6539,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3585,(R Z7320 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R Z7640 u92 92),(R u65 Z117 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨(R u38 Z2045 38),Z5964,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2986,(R (R Z6827 u92 92) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),Z4144,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),Z5192,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2278 108),Z6143,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3201 u46 46),Z7006,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z498,Z4466,Z498,Z498⟩,⟨Z1496,(R (R Z5348 u86 86) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z7202 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z4792 u86 86),Z705,Z705⟩,⟨(R Z1763 u102 102),Z5662,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u38 Z2761 38),Z6591,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3620,(R (R Z7404 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R Z4905 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R (R Z5715 u36 36) u100 100),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6668 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z178,Z3978,(R Z7710 u118 118),Z178⟩,⟨Z985,(R Z5061 u84 84),Z985,Z985⟩,⟨Z2109,(R Z6022 u118 118),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6900,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,(R (R Z4238 u84 84) u112 112),Z390,Z390⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5244 u84 84),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2338,Z6202,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z7047,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2593 u118 118),Z6408,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3463,Z7251,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R (R Z7530 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z4933 u84 84) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R (R Z5770 u36 36) u100 100) u112 112),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6731,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R Z7796 u118 118),(R u65 Z232 65)⟩,⟨Z1082,(R Z5098 u112 112),Z1082,Z1082⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6052,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u108 Z3105 108),Z6943,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4292 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z5267 u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6255,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4660 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1606,Z1606⟩,⟨Z2645,(R Z6466 u92 92),Z2645,Z2645⟩,⟨Z3536,(R (R Z7293 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R (R Z7564 u24 24) u88 88) u118 118),Z87⟩,⟨(R u49 (R u1 Z827 1) 49),Z4965,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,(R Z5847 u112 112),Z2025,Z2025⟩,⟨(R u113 Z2947 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4082 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1171,(R (R Z5152 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2189,(R (R Z6114 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z6980 u92 92) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,Z4348,Z481,Z481⟩,⟨Z1464,(R Z5311 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z6343 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R Z7156 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z677,(R (R Z4758 u36 36) u100 100),Z677,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6548,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3594,Z7356,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R Z7645 u92 92),(R u65 Z128 65)⟩,⟨Z940,Z5009,Z940,Z940⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5974 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z2990 u26 26),(R Z6854 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4164,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6159,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u110 Z3215 110),Z7013,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u90 Z502 90),Z4482,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1502,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R Z7206 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z711,(R (R Z4803 u36 36) u100 100),Z711,Z711⟩,⟨(R Z1789 u36 36),(R (R Z5669 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2769 38),Z6600,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3639,(R Z7424 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,(R (R Z7512 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R (R Z4911 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),Z5737,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,(R Z6712 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z3986 u86 86),Z7741,(R (R Z191 u84 84) u100 100)⟩,⟨Z1025,(R Z5066 u84 84),Z1025,Z1025⟩,⟨Z2121,Z6027,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6908,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4250 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨(R u110 Z2384 110),Z6211,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3256 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R (R Z4580 u36 36) u100 100),Z565,Z565⟩,⟨Z1542,(R (R Z5399 u86 86) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6424,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7257,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R (R Z7539 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4939 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2001,Z2001⟩,⟨(R (R Z2911 u88 88) u118 118),Z6747,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,Z7802,(R u65 Z239 65)⟩,⟨Z1086,Z5127,Z1086,Z1086⟩,⟨(R u110 Z2167 110),Z6068,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u108 Z3114 108),(R (R Z6949 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4300 u86 86) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1402,Z1402⟩,⟨(R (R Z2475 u44 44) u46 46),Z6264,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3273 63),(R Z7112 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R Z5503 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2658,(R Z6482 u92 92),Z2658,Z2658⟩,⟨Z3543,(R (R Z7309 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7575 u92 92),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4987 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4122 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5156 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6122 u92 92),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3166 127),(R Z6990 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4428,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1478,(R Z5320 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7171,Z3328,Z3328⟩⟩,⟨⟨Z692,(R (R (R Z4774 u36 36) u84 84) u100 100),Z692,Z692⟩,⟨(R u38 Z1729 38),Z5636,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2707 49),(R Z6563 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3604,Z7387,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7665 u92 92) u118 118),Z141⟩,⟨(R Z964 u84 84),(R (R Z5014 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5991,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u90 Z3004 90),Z6862,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),(R (R Z5203 u84 84) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,Z6168,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7020 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨Z1509,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7212 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4860 u36 36) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1812 u100 100),Z5700,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z6622 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R (R Z7498 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z730 15),(R (R Z4866 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6632,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z162,Z3881,(R (R Z7685 u92 92) u118 118),Z162⟩,⟨Z972,(R (R Z5020 u36 36) u100 100),Z972,Z972⟩,⟨Z2087,Z5998,Z2087,Z2087⟩,⟨Z3012,Z6884,Z3012,Z3012⟩⟩,⟨⟨(R Z376 u24 24),(R Z4204 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1331 90),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2319 u46 46),(R Z6186 u92 92),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3241 63),Z7035,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4548,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,(R Z5370 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z7225 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R (R Z4921 u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),Z5750,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2882 u24 24),(R Z6719 u92 92),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),Z4004,Z7756,(R u1 Z206 1)⟩,⟨Z1063,(R Z5075 u86 86),Z1063,Z1063⟩,⟨Z2134,Z6036,Z2134,Z2134⟩,⟨Z3080,Z6917,Z3080,Z3080⟩⟩,⟨⟨(R Z405 u88 88),(R Z4268 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1382,(R Z5257 u84 84),Z1382,Z1382⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z6228 u118 118),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u127 Z3261 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4632,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6454 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,(R Z7270 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R (R Z7546 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),(R Z4946 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2009,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2009,Z2009⟩,⟨(R u49 Z2927 49),(R Z6762 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u38 Z263 38),Z4052,Z7841,(R u38 Z263 38)⟩,⟨(R Z1100 u24 24),Z5137,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z6095 u118 118),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u63 Z3128 63),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,(R Z4312 u86 86),Z455,Z455⟩,⟨Z1413,(R (R Z5294 u84 84) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z6287 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),Z7134,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4710 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5600,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2678,Z6512,Z2678,Z2678⟩,⟨Z3572,(R (R Z7317 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7620,(R u1 Z104 1)⟩,⟨(R Z888 u26 26),(R (R Z4992 u36 36) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2039,Z5959,Z2039,Z2039⟩,⟨Z2968,(R (R Z6805 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),Z4138,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1257 u26 26),(R Z5188 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2241,Z6135,Z2241,Z2241⟩,⟨Z3195,Z6998,Z3195,Z3195⟩⟩,⟨⟨(R u90 Z495 90),(R Z4456 u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1491,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩,⟨⟨(R Z697 u46 46),(R Z4788 u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5659 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),Z6575,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R (R Z7401 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u65 Z20 65)⟩,⟨(R u15 Z736 15),Z4886,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1880 38),(R (R Z5712 u36 36) u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z166 u36 36),Z3902,(R Z7695 u118 118),(R Z166 u36 36)⟩,⟨Z979,Z5055,Z979,Z979⟩,⟨Z2105,Z6007,Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6893,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,(R (R (R Z4216 u36 36) u84 84) u100 100),Z380,Z380⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5239 u84 84),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u110 Z2329 110),Z6196,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3249 127),Z7044,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4568 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1529,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7236 u92 92) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7525 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4927 u36 36) u84 84) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1937 38),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2891,Z6728,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z225 65),Z4018,Z7770,(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5084 u86 86) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,(R (R Z6047 u24 24) u88 88),Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z6933,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),(R (R Z5264 u84 84) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6240 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4640,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5454 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6460 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R Z7290 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R (R Z7554 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R u79 Z790 79),(R Z4951 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2019,(R Z5819 u112 112),Z2019,Z2019⟩,⟨(R u113 Z2940 113),Z6778,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨(R Z1153 u24 24),Z5146,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2179 110),Z6107,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3152 127),(R Z6974 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z470,(R (R Z4332 u36 36) u100 100),Z470,Z470⟩,⟨Z1447,(R (R Z5308 u84 84) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6302 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,Z7145,Z3318,Z3318⟩⟩,⟨⟨Z669,(R (R Z4741 u36 36) u100 100),Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6542,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3589,Z7325,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7641 u92 92) u118 118),(R u65 Z118 65)⟩,⟨Z922,(R (R Z5002 u36 36) u100 100),Z922,Z922⟩,⟨(R u38 Z2046 38),Z5967,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2987 u26 26),(R Z6828 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4146,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R (R Z5195 u84 84) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2284 108),Z6144,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3203 u46 46),(R Z7007 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u90 Z499 90),Z4468,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1497,(R Z5350 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2539 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4795 u86 86) u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1786 u36 36),(R (R Z5665 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2762,(R Z6595 u118 118),Z2762,Z2762⟩,⟨Z3632,(R (R Z7408 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3699,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4906,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z5716 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3980,Z7720,(R Z188 u84 84)⟩,⟨Z986,(R Z5062 u84 84),Z986,Z986⟩,⟨Z2110,(R Z6023 u118 118),Z2110,Z2110⟩,⟨(R u127 Z3051 127),Z6901,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z392,(R Z4242 u84 84),Z392,Z392⟩,⟨(R u90 Z1339 90),(R Z5245 u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2347,Z6203,Z2347,Z2347⟩,⟨(R u127 Z3253 127),Z7050,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4575 u36 36) u100 100) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1536,Z1536⟩,⟨Z2594,Z6411,Z2594,Z2594⟩,⟨Z3464,Z7254,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R (R Z7532 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z4934 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z5771 u36 36) u100 100),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6734 u24 24) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4032,Z7797,(R u65 Z233 65)⟩,⟨Z1083,Z5101,Z1083,Z1083⟩,⟨(R u108 Z2164 108),(R Z6054 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3108,Z6945,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z437 65),(R Z4294 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4664,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R (R Z5470 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,(R Z6467 u92 92),Z2647,Z2647⟩,⟨Z3538,Z7296,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R (R Z7565 u24 24) u88 88),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4980,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R Z5869 u112 112),Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4084 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1174,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R (R Z6115 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z6981 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4352,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1468,(R Z5315 u86 86),Z1468,Z1468⟩,⟨(R u113 Z2527 113),(R Z6344 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7157,Z3324,Z3324⟩⟩,⟨⟨Z682,Z4766,Z682,Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5614 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6558,Z2700,Z2700⟩,⟨Z3595,Z7361,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7646 u92 92),(R u65 Z129 65)⟩,⟨Z941,Z5010,Z941,Z941⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5976 u24 24) u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R Z2991 u26 26),Z6855,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R (R Z5200 u84 84) u86 86),Z1273,Z1273⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6161 u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u110 Z3219 110),(R Z7014 u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u90 Z504 90),Z4484,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1503,(R Z5356 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7207 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4839 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1791,(R (R Z5670 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u38 Z2773 38),Z6603,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3641,(R Z7459 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R (R Z7513 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z4917 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z5743 u112 112),Z1923,Z1923⟩,⟨Z2870,Z6713,Z2870,Z2870⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z3988 u86 86),Z7742,(R (R Z192 u84 84) u100 100)⟩,⟨Z1031,(R (R Z5069 u84 84) u112 112),Z1031,Z1031⟩,⟨Z2125,Z6028,Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6909,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z401,(R Z4256 u86 86),Z401,Z401⟩,⟨Z1356,(R Z5251 u84 84),Z1356,Z1356⟩,⟨(R u110 Z2393 110),Z6212,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R (R Z4584 u36 36) u100 100),Z567,Z567⟩,⟨(R u90 Z1545 90),(R Z5400 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2598 49),Z6428,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7263 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R Z7540 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R Z4940 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2002,Z2002⟩,⟨Z2912,Z6749,Z2912,Z2912⟩⟩,⟨⟨Z247,Z4040,Z7807,Z247⟩,⟨Z1093,(R (R Z5128 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u110 Z2168 110),Z6070,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3119 u92 92),(R (R Z6951 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4304 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1403,Z1403⟩,⟨(R (R Z2476 u44 44) u46 46),Z6267,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3274 63),(R (R Z7116 u92 92) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4692,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5507,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2665,(R (R Z6487 u92 92) u118 118),Z2665,Z2665⟩,⟨Z3553,(R (R Z7310 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7598,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4988,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2032 38),Z5915,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2958 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4124 u84 84),Z300,Z300⟩,⟨(R Z1180 u88 88),Z5170,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2219 108),(R Z6123 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3175,Z6991,Z3175,Z3175⟩⟩,⟨⟨Z486,(R (R Z4432 u36 36) u100 100),Z486,Z486⟩,⟨Z1479,(R (R Z5323 u86 86) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,(R Z7172 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z693 u46 46),(R Z4776 u84 84),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u38 Z1730 38),Z5637,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2719 49),(R Z6564 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7395 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z147,Z3875,(R Z7670 u92 92),Z147⟩,⟨(R Z965 u84 84),(R (R Z5016 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z5992,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u90 Z3006 90),Z6868,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨(R u90 Z1321 90),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,Z6172,Z2312,Z2312⟩,⟨(R u63 Z3234 63),Z7021,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4508,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,(R Z5365 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R (R Z7213 u24 24) u88 88) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z718,(R (R Z4861 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1813 u100 100),(R Z5702 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6623 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,(R (R Z7491 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30504 ok30504)
